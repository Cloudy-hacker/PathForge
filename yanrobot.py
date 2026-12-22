#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
yanrobot.py — конструктор комнат (1..5) + решатель алгоритма робота.
Чистый Python, ТОЛЬКО стандартная библиотека (tkinter). Ни pip, ни интернет,
ни компиляция не нужны. Запуск:  python yanrobot.py   (или F5 в IDLE).

Режимы:
  * single    (ПО УМОЛЧАНИЮ) — отдельная ОПТИМАЛЬНАЯ программа на каждую комнату.
                Точный BFS по состояниям «позиция робота + маска закрашенных
                звёзд». Маршрут гарантированно минимален по числу команд.
  * universal — ОДНА программа, которая синхронно проходит все комнаты.
                Точный BFS по произведению позиций × маска звёзд, но на
                упакованных int-ключах (быстро/мало памяти). Включается вручную;
                если единой программы нет или задача слишком велика — честно
                сообщает причину и сразу печатает отдельные программы (fallback).

Клетки:  R старт | F флаг | ★ цель(красим) | ▒ уже(не красим) | . пусто | █ блок
Стены:   рёбра между соседними клетками (walls_h / walls_v). Граница поля = стена.
Правила: fill_cell только на ★/▒ (пусто и флаг не красим); флаг в конце достигается,
         но не красится; Повторить N раз только для прогонов move_* длиной >=3
         (пары по 2 остаются развёрнутыми); лишних команд не генерируется.
"""

import tkinter as tk
from tkinter import ttk
from tkinter.scrolledtext import ScrolledText
from collections import deque
import copy
import math

# ------------------------------- константы --------------------------------
DIRS = [("up", -1, 0), ("down", 1, 0), ("left", 0, -1), ("right", 0, 1)]  # имя, dr, dc
MAX_ROOMS = 5
MAX_DIM = 8
UNIVERSAL_LIMIT = 3_000_000   # лимит состояний для universal (дальше — честная ошибка)

# инструменты палитры: (код_клетки, подпись, фон, текст)
TOOLS = [
    ("R", "R робот",  "#ffe14d", "#222"),
    ("F", "F флаг",   "#7ed321", "#111"),
    ("*", "★ нужно",  "#b9c0e8", "#222"),
    ("u", "▒ уже",    "#cfcfcf", "#222"),
    (".", ". пусто",  "#fbf3d0", "#222"),
    ("#", "█ блок",   "#5b5470", "#fff"),
]
TOOL_BY_CODE = {t[0]: t for t in TOOLS}
GLYPH = {"R": "R", "F": "F", "*": "★", "u": "▒", ".": "", "#": "█"}

WALL_ON, WALL_OFF = "#5b5470", "#e7dcc0"
BG, CELL, EDGE = "#fdf6dd", 38, 7




# ============================ ЯДРО: геометрия комнаты ======================
def can_move(room, a, b):
    """a,b = (r,c). False если выход за поле, блок '#' или стена между ними."""
    if not (0 <= b[0] < room["rows"] and 0 <= b[1] < room["cols"]):
        return False
    if room["cells"][b[0]][b[1]] == "#":
        return False
    dr = b[0] - a[0]
    dc = b[1] - a[1]
    if dr == 1 and dc == 0:   # вниз: стена между (r,c)-(r+1,c) ключ (a)
        return (a[0], a[1]) not in room["walls_h"]
    if dr == -1 and dc == 0:  # вверх: ключ (b)
        return (b[0], b[1]) not in room["walls_h"]
    if dc == 1 and dr == 0:   # вправо: ключ (a)
        return (a[0], a[1]) not in room["walls_v"]
    if dc == -1 and dr == 0:  # влево: ключ (b)
        return (b[0], b[1]) not in room["walls_v"]
    return False


def fill_ok(room, p):
    return room["cells"][p[0]][p[1]] in ("*", "u")


def analyze_room(room, label):
    """Проверяет комнату и возвращает (start, finish, targets_list, blocked_set).
    Бросает ValueError с понятным текстом, если комната невалидна/недостижима."""
    start = finish = None
    targets = []
    blocked = set()
    for r in range(room["rows"]):
        for c in range(room["cols"]):
            ch = room["cells"][r][c]
            if ch == "R":
                if start is not None:
                    raise ValueError(f"{label}: больше одного робота 'R'")
                start = (r, c)
            elif ch == "F":
                if finish is not None:
                    raise ValueError(f"{label}: больше одного флага 'F'")
                finish = (r, c)
            elif ch == "*":
                targets.append((r, c))
            elif ch == "#":
                blocked.add((r, c))
    if start is None:
        raise ValueError(f"{label}: нет робота 'R' (выбери инструмент R и кликни клетку)")
    if finish is None and room.get("fin_on_start"):
        finish = start                   # финиш прямо на клетке старта

    # достижимость целей и флага из старта (простой BFS по клеткам)
    seen = {start}
    q = deque([start])
    while q:
        cur = q.popleft()
        for nm, dr, dc in DIRS:
            nxt = (cur[0] + dr, cur[1] + dc)
            if can_move(room, cur, nxt) and nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    bad = [p for p in targets if p not in seen]
    if bad:
        raise ValueError(f"{label}: недостижимые ★ {bad} (проверь стены/блоки)")
    if finish is not None and finish not in seen:
        raise ValueError(f"{label}: флаг 'F' недостижим")
    return start, finish, targets, blocked


# ================== РЕШАТЕЛЬ: single (точный, оптимальный) =================
def solve_single(room, label):
    """Точный BFS по состояниям (позиция робота, маска закрашенных звёзд).
    Гарантирует минимум команд программы (move + fill), а не только кратчайшие
    пути между звёздами, как было в прежней жадной версии."""
    start, finish, targets, _ = analyze_room(room, label)
    bit = {t: i for i, t in enumerate(targets)}
    full = (1 << len(targets)) - 1
    start_state = (start, 0)

    def is_goal(st):
        return st[1] == full and (finish is None or st[0] == finish)

    parent = {start_state: None}       # страж начала -> реконструкция не упадёт
    q = deque([start_state])
    goal = start_state if is_goal(start_state) else None

    def try_add(ns, st, kind, di):
        """Вставляет ns в parent ДО проверки цели (без KeyError при реконструкции)."""
        if ns in parent:
            return False
        parent[ns] = (st, kind, di)
        if is_goal(ns):
            return True
        q.append(ns)
        return False

    while goal is None and q:
        st = q.popleft()
        cur, mask = st
        for di, (nm, dr, dc) in enumerate(DIRS):
            nxt = (cur[0] + dr, cur[1] + dc)
            if not can_move(room, cur, nxt):
                continue
            ns = (nxt, mask)
            if try_add(ns, st, 0, di):
                goal = ns
                break
        if goal is not None:
            break
        # FILL: только если робот на звезде и она ещё не закрашена
        b = bit.get(cur)
        if b is not None and not (mask >> b) & 1:
            ns = (cur, mask | (1 << b))
            if try_add(ns, st, 1, 0):
                goal = ns

    if goal is None:                   # недостижимые звёзды уже пойманы в analyze_room
        raise RuntimeError(f"{label}: маршрут не найден")

    rev = []
    cur = goal
    while parent[cur] is not None:
        prev, kind, di = parent[cur]
        rev.append((kind, di))
        cur = prev
    rev.reverse()

    cmds = []
    cur = start
    for kind, di in rev:
        if kind == 0:
            nm, dr, dc = DIRS[di]
            nxt = (cur[0] + dr, cur[1] + dc)
            cmds.append("move_" + nm)
            cur = nxt
        else:
            cmds.append("fill_cell")
    return cmds


# ============================ РЕШАТЕЛЬ: universal (точный) ================
def _pack(poss, cols_per):
    p = 0
    for i, pc in enumerate(poss):
        p |= (pc[0] * cols_per[i] + pc[1]) << (i * 6)   # 6 бит/комната (<=64 клеток)
    return p


def _unpack(packed, cols_per):
    out = []
    for i, cols in enumerate(cols_per):
        idx = (packed >> (i * 6)) & 0x3F
        out.append((idx // cols, idx % cols))
    return out


def _step_all(rooms, poss, dr, dc):
    """Синхронный ход всех роботов. None, если хоть один сходить не может:
    в тренажёре такой ход ломает программу, робот НЕ остаётся на месте."""
    np = []
    for ri, cur in enumerate(poss):
        cand = (cur[0] + dr, cur[1] + dc)
        if not can_move(rooms[ri], cur, cand):
            return None
        np.append(cand)
    return np


def solve_universal(rooms):
    n = len(rooms)
    cols_per, starts, finishes = [], [], []
    gbit = {}                          # (ri, (r,c)) -> глобальный бит
    bit = 0
    for ri, rm in enumerate(rooms):
        cols_per.append(rm["cols"])
        st, fi, tg, _ = analyze_room(rm, f"Комната {ri + 1}")
        starts.append(st)
        finishes.append(fi)
        for t in tg:
            gbit[(ri, t)] = bit
            bit += 1
    if bit > 60:
        raise RuntimeError("слишком много ★ для универсального режима (>60); используй «отдельная программа»")
    full = (1 << bit) - 1
    start_state = (_pack(starts, cols_per), 0)

    def is_goal(st):
        if st[1] != full:
            return False
        poss = _unpack(st[0], cols_per)
        for ri in range(n):
            if finishes[ri] is not None and poss[ri] != finishes[ri]:
                return False
        return True

    parent = {start_state: None}       # страж начала -> реконструкция не упадёт
    q = deque([start_state])
    goal = None
    if is_goal(start_state):
        goal = start_state

    def try_add(ns, st, kind, di):
        """Вставляет ns в parent ДО проверки цели => goal всегда в parent (нет KeyError)."""
        if ns in parent:
            return False
        parent[ns] = (st, kind, di)
        if is_goal(ns):
            return True
        q.append(ns)
        return False

    visited = 0
    while goal is None and q:
        st = q.popleft()
        visited += 1
        if visited > UNIVERSAL_LIMIT:
            raise RuntimeError(
                f"задача слишком велика для универсального перебора (>{UNIVERSAL_LIMIT} состояний). "
                "Переключись на режим «отдельная программа» или уменьши комнаты/★."
            )
        poss = _unpack(st[0], cols_per)
        # MOVE
        for di, (nm, dr, dc) in enumerate(DIRS):
            np = _step_all(rooms, poss, dr, dc)
            if np is None:               # невыполнимый ход не генерируем
                continue
            ns = (_pack(np, cols_per), st[1])
            if try_add(ns, st, 0, di):
                goal = ns
                break
        if goal is not None:
            break
        # FILL: только если ВСЕ роботы на ★/▒ И это реально красит новую звезду
        if all(fill_ok(rooms[ri], poss[ri]) for ri in range(n)):
            nmask = st[1]
            for ri in range(n):
                b = gbit.get((ri, poss[ri]))
                if b is not None:
                    nmask |= (1 << b)
            if nmask != st[1]:         # иначе команда бесполезна -> не выдаём
                ns = (st[0], nmask)
                if try_add(ns, st, 1, 0):
                    goal = ns

    if goal is None:
        raise RuntimeError(
            "единой программы для этих комнат не существует (роботы не могут синхронно "
            "закрасить ★ / дойти до флагов). Используй «отдельная программа» или поправь стены/роли."
        )

    # реконструкция (безопасна: каждая цель вставлена в parent через try_add)
    rev = []
    cur = goal
    while parent[cur] is not None:
        prev, kind, di = parent[cur]
        rev.append((kind, di))
        cur = prev
    rev.reverse()

    cmds = []
    poss = list(starts)
    # стартовый fill, если роботы уже на ★ (и это красит что-то новое)
    if all(fill_ok(rooms[ri], poss[ri]) for ri in range(n)) and \
       any(gbit.get((ri, poss[ri])) is not None for ri in range(n)):
        cmds.append("fill_cell")
    for kind, di in rev:
        if kind == 0:
            nm, dr, dc = DIRS[di]
            poss = _step_all(rooms, poss, dr, dc)
            cmds.append("move_" + nm)
        else:
            cmds.append("fill_cell")
    return cmds


# ============================ упаковка + рендер ===========================
def compress(cmds):
    """Прогон одинаковых move_* длиной >=3 -> ('repeat', N, cmd). Пары (2) НЕ пакуем."""
    out, i, m = [], 0, len(cmds)
    while i < m:
        cur = cmds[i]
        if cur.startswith("move_"):
            j = i
            while j < m and cmds[j] == cur:
                j += 1
            run = j - i
            if run >= 3:
                out.append(("repeat", run, cur))
            else:
                out.extend(("cmd", cur) for _ in range(run))
            i = j
        else:
            out.append(("cmd", cur))
            i += 1
    return out


def render_room(room, cmds):
    """ASCII-схема комнаты (| и --- = стены) с порядком посещения клеток.
    SS = старт, цифры = номер команды, o = закрашенная ★. Плюс список нарушений."""
    start, finish, targets, _ = analyze_room(room, "")
    if finish is None and room.get("fin_on_start"):
        finish = start
    mark = {"R": ".", "F": "F", "*": "*", "u": "u", ".": " ", "#": "#"}
    D = {nm: (dr, dc) for nm, dr, dc in DIRS}
    order, painted, notes, pos = {start: "SS"}, set(), [], start
    for i, cmd in enumerate(cmds, 1):
        if cmd == "fill_cell":
            if not fill_ok(room, pos):
                notes.append(f"! команда {i}: fill_cell на клетке {pos} — там красить нельзя")
            elif pos in targets:
                painted.add(pos)
            continue
        dr, dc = D[cmd[5:]]
        nxt = (pos[0] + dr, pos[1] + dc)
        if not can_move(room, pos, nxt):
            notes.append(f"! команда {i}: {cmd} из {pos} невозможен (стена/край)")
            break
        pos = nxt
        order.setdefault(pos, f"{i % 100:2d}")
    if set(targets) - painted:
        notes.append(f"! остались незакрашенные ★ {sorted(set(targets) - painted)}")
    if finish is not None and pos != finish:
        notes.append(f"! робот остановился в {pos}, а финиш в {finish}")
    lines = []
    for r in range(room["rows"]):
        lines.append("+" + "+".join("----" for _ in range(room["cols"])) + "+")
        cells = []
        for c in range(room["cols"]):
            m = "o" if (r, c) in painted else mark[room["cells"][r][c]]
            if (r, c) == start and finish == start:
                m = "F"
            cells.append(order.get((r, c), "  ") + m + " ")
        seps = ["|" if (r, c) in room["walls_v"] else " " for c in range(room["cols"] - 1)]
        row = [cells[0]]
        for sep, cell in zip(seps, cells[1:]):
            row += [sep, cell]
        lines.append("|" + "".join(row) + "|")
    lines.append("+" + "+".join("----" for _ in range(room["cols"])) + "+")
    return lines + notes


def render_block(header, cmds, rooms=()):
    lines = [header, "Программа"]
    if not cmds:
        lines.append("(нет команд — всё уже сделано)")
    for kind, *rest in compress(cmds):
        if kind == "cmd":
            lines.append(rest[0])
        else:
            cnt, cmd = rest
            lines.append(f"Повторить {cnt} раз:")
            lines.append("    " + cmd)
    for i, rm in enumerate(rooms):
        lines += ["", f"Маршрут: комната {i + 1}  (SS старт, цифры = номер команды, o = закрашено, | и --- = стены)"]
        try:
            lines += render_room(rm, cmds)
        except ValueError as ex:
            lines.append(f"  (схема недоступна: {ex})")
    return "\n".join(lines) + "\n"


def solve_all(rooms, mode):
    if mode == "single":
        out = ""
        for i, rm in enumerate(rooms):
            try:
                out += render_block(f"### КОМНАТА {i + 1}", solve_single(rm, f"Комната {i + 1}"), rooms=[rm])
            except (ValueError, RuntimeError) as ex:
                out += f"### КОМНАТА {i + 1}\nОШИБКА: {ex}\n"
            out += "\n"
        return out
    else:
        try:
            return render_block("### УНИВЕРСАЛЬНАЯ ПРОГРАММА (все комнаты)", solve_universal(rooms), rooms=rooms)
        except (ValueError, RuntimeError) as ex:
            # авто-fallback: единой программы нет/не влезла -> сразу печатаем отдельные
            fallback = solve_all(rooms, "single")
            return (f"ЕДИНАЯ ПРОГРАММА НЕ НАЙДЕНА: {ex}\n"
                    "Ниже — отдельные оптимальные программы для каждой комнаты:\n\n"
                    + fallback)


# ================================ GUI =====================================
FONT = ("Segoe UI", 9)
CELL, EDGE = 32, 6                                  # клетка и полоска-стена, px


def _star_pts(cx, cy, R, r):
    pts = []
    for k in range(10):
        a = -math.pi / 2 + k * math.pi / 5
        rad = R if k % 2 == 0 else r
        pts += [cx + rad * math.cos(a), cy + rad * math.sin(a)]
    return pts


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("yanrobot — конструктор комнат + решатель")
        self.configure(bg=BG)
        self.rooms, self.current, self._building = [], 0, False
        self.geometry("1000x560")
        self.minsize(720, 420)
        self._build_left()
        self._build_right()
        self.set_room_count(2)

    # ---- слева: управление + вкладки + поле ----
    def _build_left(self):
        left = tk.Frame(self, bg=BG)
        left.pack(side="left", fill="y", padx=6, pady=6)

        f = tk.Frame(left, bg=BG)
        f.pack(anchor="w")
        tk.Label(f, text="Комнат:", bg=BG, font=FONT).pack(side="left")
        self.spin_rooms = ttk.Spinbox(f, from_=1, to=MAX_ROOMS, width=2)
        self.spin_rooms.set(2)
        self.spin_rooms.pack(side="left", padx=2)
        ttk.Button(f, text="ОК", width=3, command=self._on_apply_rooms).pack(side="left")
        self.mode = tk.StringVar(value="single")      # ПО УМОЛЧАНИЮ точный BFS на комнату
        for txt, val in (("отдельная на каждую комнату", "single"),
                         ("одна на все комнаты", "universal")):
            ttk.Radiobutton(f, text=txt, value=val, variable=self.mode).pack(side="left", padx=(10, 0))

        f = tk.Frame(left, bg=BG)
        f.pack(anchor="w", pady=(4, 0))
        tk.Label(f, text="Инструмент:", bg=BG, font=FONT).pack(side="left")
        self.tool = tk.StringVar(value="*")
        for code, label, bgc, fgc in TOOLS:
            tk.Radiobutton(f, text=label, value=code, variable=self.tool, indicatoron=False,
                           bg=bgc, fg=fgc, font=FONT, padx=5, bd=1, relief="solid").pack(side="left", padx=1)

        f = tk.Frame(left, bg=BG)
        f.pack(anchor="w", pady=(4, 0))
        tk.Label(f, text="Строк:", bg=BG, font=FONT).pack(side="left")
        self.spin_rows = ttk.Spinbox(f, from_=1, to=MAX_DIM, width=2)
        self.spin_rows.set(3)
        self.spin_rows.pack(side="left", padx=2)
        tk.Label(f, text="Столбцов:", bg=BG, font=FONT).pack(side="left")
        self.spin_cols = ttk.Spinbox(f, from_=1, to=MAX_DIM, width=2)
        self.spin_cols.set(3)
        self.spin_cols.pack(side="left", padx=2)
        ttk.Button(f, text="Размер", command=self._on_resize).pack(side="left", padx=2)
        self.apply_all = tk.BooleanVar(value=False)
        ttk.Checkbutton(f, text="ко всем", variable=self.apply_all).pack(side="left", padx=2)
        ttk.Button(f, text="Очистить", command=self._on_clear).pack(side="left", padx=2)
        ttk.Button(f, text="Копировать во все", command=self._on_copy_room_to_all).pack(side="left", padx=2)

        self.nb = ttk.Notebook(left)
        self.nb.pack(fill="x", pady=(4, 0))
        self.nb.bind("<<NotebookTabChanged>>", self._on_tab_changed)
        self.canvas = tk.Canvas(left, bg=WALL_OFF, highlightthickness=0)   # полоски между клетками
        self.canvas.pack(anchor="nw", pady=4)
        self.canvas.bind("<Button-1>", self._on_click)
        tk.Label(left, bg=BG, fg="#666", font=FONT,
                 text="клик по клетке — инструмент, клик по полоске — стена").pack(anchor="w")

    # ---- справа: кнопки + ответ ----
    def _build_right(self):
        right = tk.Frame(self, bg=BG)
        right.pack(side="left", fill="both", expand=True, padx=(0, 6), pady=6)
        f = tk.Frame(right, bg=BG)
        f.pack(anchor="w")
        ttk.Button(f, text="▶ Решить задачу", command=self._on_solve).pack(side="left")
        ttk.Button(f, text="Копировать ответ", command=self._on_copy).pack(side="left", padx=6)
        self.out = ScrolledText(right, font=("Consolas", 9), bg="#1f2430", fg="#d6ffd6",
                                insertbackground="#fff")
        self.out.pack(fill="both", expand=True, pady=(4, 0))
        self._set_out("Настрой комнаты и нажми «Решить задачу».\n"
                      "Если робот стоит на шахматной клетке — кликни по нему инструментом F.\n"
                      "Под программой нарисован маршрут: строк со знаком «!» быть не должно.\n")

    # ---------------- состояния комнат ----------------
    def _default_room(self, rows=3, cols=3):
        cells = [["." for _ in range(cols)] for _ in range(rows)]
        if rows and cols:
            cells[0][0] = "R"
        return {"rows": rows, "cols": cols, "cells": cells,
                "walls_h": set(), "walls_v": set(), "fin_on_start": False}

    def set_room_count(self, n):
        n = max(1, min(MAX_ROOMS, n))
        while len(self.rooms) < n:
            self.rooms.append(self._default_room())
        del self.rooms[n:]
        if self.current >= n:
            self.current = 0
        self._building = True
        for w in self.nb.winfo_children():
            w.destroy()   # destroy снимает вкладку с Notebook; forget оставлял осиротевшие фреймы и падал при повторе
        for i in range(n):
            self.nb.add(tk.Frame(self.nb, bg=BG), text=f"Комната {i + 1}")
        self._building = False
        self.nb.select(self.current)
        self._sync_pending()
        self._redraw_grid()

    def _sync_pending(self):
        r = self.rooms[self.current]
        self.spin_rows.delete(0, "end"); self.spin_rows.insert(0, str(r["rows"]))
        self.spin_cols.delete(0, "end"); self.spin_cols.insert(0, str(r["cols"]))

    def _on_apply_rooms(self):
        try:
            n = int(self.spin_rooms.get())
        except ValueError:
            n = 1
        self.set_room_count(n)

    def _on_tab_changed(self, _ev=None):
        if self._building:
            return
        self.current = self.nb.index(self.nb.select())
        self._sync_pending()
        self._redraw_grid()

    def _on_resize(self):
        try:
            rows = max(1, min(MAX_DIM, int(self.spin_rows.get())))
            cols = max(1, min(MAX_DIM, int(self.spin_cols.get())))
        except ValueError:
            return
        if self.apply_all.get():
            # размер задаётся ДО рисования: у всех комнат разметка сбрасывается
            self.rooms = [self._default_room(rows, cols) for _ in self.rooms]
        else:
            self.rooms[self.current] = self._default_room(rows, cols)
        self._redraw_grid()

    def _on_clear(self):
        r = self.rooms[self.current]
        blank = self._default_room(r["rows"], r["cols"])
        if self.apply_all.get():
            self.rooms = [copy.deepcopy(blank) for _ in self.rooms]
        else:
            self.rooms[self.current] = blank
        self._redraw_grid()

    def _on_copy_room_to_all(self):
        """Копирует РАЗМЕТКУ текущей комнаты (роли R/*/F/u/.# и стены) в остальные
        вкладки — удобно для универсального режима, где комнаты одинаковые."""
        src = self.rooms[self.current]
        for i, _ in enumerate(self.rooms):
            if i != self.current:
                self.rooms[i] = copy.deepcopy(src)
        self._redraw_grid()

    # ---------------- отрисовка сетки (спрайты рисуются кодом, без файлов) ----
    def _redraw_grid(self):
        cv, room = self.canvas, self.rooms[self.current]
        rows, cols, step = room["rows"], room["cols"], CELL + EDGE
        cv.delete("all")
        cv.config(width=cols * step + 2 * EDGE, height=rows * step + 2 * EDGE)
        # внешняя рамка = стены по периметру
        cv.create_rectangle(EDGE / 2, EDGE / 2, cols * step + 1.5 * EDGE, rows * step + 1.5 * EDGE,
                            width=EDGE, outline=WALL_ON)
        for r in range(rows):
            for c in range(cols):
                self._draw_cell(room, r, c)
                x, y = c * step + EDGE, r * step + EDGE
                if c < cols - 1 and (r, c) in room["walls_v"]:      # стена справа от (r,c)
                    cv.create_line(x + CELL + EDGE / 2, y, x + CELL + EDGE / 2, y + CELL,
                                   width=EDGE, fill=WALL_ON)
                if r < rows - 1 and (r, c) in room["walls_h"]:      # стена снизу от (r,c)
                    cv.create_line(x, y + CELL + EDGE / 2, x + CELL, y + CELL + EDGE / 2,
                                   width=EDGE, fill=WALL_ON)

    def _draw_cell(self, room, r, c):
        cv, ch = self.canvas, room["cells"][r][c]
        x, y = c * (CELL + EDGE) + EDGE, r * (CELL + EDGE) + EDGE
        m = CELL // 2
        cv.create_rectangle(x, y, x + CELL, y + CELL, fill="#fbf3d0", outline=WALL_OFF)
        if ch == "#":                                   # ✕ — запретная клетка
            cv.create_rectangle(x, y, x + CELL, y + CELL, fill="#efe4cf", outline=WALL_OFF)
            cv.create_line(x + 9, y + 9, x + CELL - 9, y + CELL - 9, fill="#9aa0b4", width=2)
            cv.create_line(x + CELL - 9, y + 9, x + 9, y + CELL - 9, fill="#9aa0b4", width=2)
        fin = ch == "F" or (ch == "R" and room.get("fin_on_start"))
        if fin:                                         # шахматный узор = финиш
            k = CELL // 4
            for i in range(4):
                for j in range(4):
                    cv.create_rectangle(x + i * k, y + j * k, x + (i + 1) * k, y + (j + 1) * k,
                                        fill=("#ffffff" if (i + j) % 2 == 0 else "#8a8fb8"), outline="")
        if ch in ("*", "u"):                           # ★ серая = надо закрасить, зелёная = уже
            cv.create_polygon(_star_pts(x + m, y + m + 1, 12, 5.5), outline="",
                              fill=("#8a8fb8" if ch == "*" else "#3fbf5a"))
        if ch == "R":                                  # робот
            cv.create_oval(x + 7, y + 3, x + CELL - 7, y + CELL - 2, fill="#ffd400", outline="#333", width=2)
            cv.create_rectangle(x + 10, y + 10, x + CELL - 10, y + 19, fill="#222", outline="")
            for ex in (12, 18):
                cv.create_oval(x + ex, y + 12, x + ex + 4, y + 17, fill="#fff", outline="")

    def _click_cell(self, r, c):
        tool = self.tool.get()
        room = self.rooms[self.current]
        cells = room["cells"]
        if tool == "F" and cells[r][c] == "R":  # финиш прямо на старте: клик F по роботу
            room["fin_on_start"] = not room["fin_on_start"]
        else:
            if tool in ("R", "F"):              # уникальные роли: убираем прежний
                for rr in range(room["rows"]):
                    for cc in range(room["cols"]):
                        if cells[rr][cc] == tool:
                            cells[rr][cc] = "."
                room["fin_on_start"] = False
            cells[r][c] = tool
        self._redraw_grid()

    def _toggle_wall_h(self, r, c):
        room = self.rooms[self.current]
        room["walls_h"].symmetric_difference_update({(r, c)})
        self._redraw_grid()

    def _toggle_wall_v(self, r, c):
        room = self.rooms[self.current]
        room["walls_v"].symmetric_difference_update({(r, c)})
        self._redraw_grid()

    def _on_click(self, ev):
        def part(v):                                    # (индекс, это клетка?) / None = рамка
            t = v - EDGE
            if t < 0:
                return None
            g, rem = divmod(t, CELL + EDGE)
            return g, rem < CELL                        # иначе полоска справа/снизу от клетки g
        room = self.rooms[self.current]
        rows, cols = room["rows"], room["cols"]
        px, py = part(ev.x), part(ev.y)
        if px is None or py is None:
            return
        cx, cellx, cy, celly = px[0], px[1], py[0], py[1]
        if cellx and celly:
            if cx < cols and cy < rows:
                self._click_cell(cy, cx)
        elif cellx:                                    # горизонтальная полоска под (cy,cx)
            if cx < cols and cy < rows - 1:
                self._toggle_wall_h(cy, cx)
        elif celly:                                    # вертикальная полоска справа от (cy,cx)
            if cy < rows and cx < cols - 1:
                self._toggle_wall_v(cy, cx)

    # ---------------- решение ----------------
    def _on_solve(self):
        text = solve_all(self.rooms, self.mode.get())
        self._set_out(text if text.strip() else "(пусто)\n")

    def _set_out(self, text):
        self.out.config(state="normal")
        self.out.delete("1.0", "end")
        self.out.insert("1.0", text)
        self.out.config(state="disabled")

    def _on_copy(self):
        self.clipboard_clear()
        self.clipboard_append(self.out.get("1.0", "end-1c"))


if __name__ == "__main__":
    App().mainloop()
