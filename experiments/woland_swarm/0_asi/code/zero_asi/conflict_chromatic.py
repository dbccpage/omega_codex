"""Exact task-system conflict graph & chromatic minimum report width (from myasi/check_tasks)."""

from __future__ import annotations

import itertools
from typing import Any, Sequence

from .types import require_int


def conflict_edges(tasks: Sequence[Sequence[tuple[int, Any]]]) -> set[tuple[int, int]]:
    """Edges join pairs given distinct answers inside a shared task."""
    edges: set[tuple[int, int]] = set()
    for task in tasks:
        verts = [v for v, _a in task]
        if len(verts) != len(set(verts)):
            raise ValueError(f"task repeats a vertex: {task!r}")
        for (u, au), (v, av) in itertools.combinations(task, 2):
            if au != av:
                edges.add((u, v) if u < v else (v, u))
    return edges


def adj_from_edges(n: int, edges: set[tuple[int, int]]) -> list[set[int]]:
    require_int(n, "n")
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def chromatic_number(n: int, edges: set[tuple[int, int]]) -> int:
    """Exact chromatic number via backtracking. Returns 0 when n == 0, 1 when edgeless."""
    require_int(n, "n")
    if n < 0:
        raise ValueError("vertex count must be nonnegative")
    if n == 0:
        return 0
    adj = adj_from_edges(n, edges)
    color = [-1] * n

    def place(v: int, k: int) -> bool:
        if v == n:
            return True
        for c in range(k):
            if all(color[u] != c for u in adj[v]):
                color[v] = c
                if place(v + 1, k):
                    return True
                color[v] = -1
        return False

    for k in range(1, n + 1):
        for i in range(n):
            color[i] = -1
        if place(0, k):
            return k
    raise RuntimeError("chromatic number exceeded n")


def count_proper(n: int, edges: set[tuple[int, int]], k: int) -> int:
    require_int(n, "n")
    require_int(k, "k")
    adj = adj_from_edges(n, edges)
    color = [-1] * n
    total = [0]

    def place(v: int) -> None:
        if v == n:
            total[0] += 1
            return
        for c in range(k):
            if all(color[u] != c for u in adj[v]):
                color[v] = c
                place(v + 1)
                color[v] = -1

    place(0)
    return total[0]


def feasible(tasks: Sequence[Sequence[tuple[int, Any]]], rho: Sequence[Any]) -> bool:
    """Return True iff every task maps equal report values to one unique answer."""
    for task in tasks:
        seen: dict[Any, Any] = {}
        for v, ans in task:
            r = rho[v]
            if r in seen and seen[r] != ans:
                return False
            seen[r] = ans
    return True


def min_reports(
    n: int,
    tasks: Sequence[Sequence[tuple[int, Any]]],
    k_limit: int | None = None,
) -> tuple[int | None, tuple[int, ...] | None]:
    require_int(n, "n")
    limit = n if k_limit is None else require_int(k_limit, "k_limit")
    for k in range(1, limit + 1):
        for rho in itertools.product(range(k), repeat=n):
            if feasible(tasks, rho):
                return k, rho
    return None, None


def minimum_report_width_check(
    n: int,
    tasks: Sequence[Sequence[tuple[int, Any]]],
    rho: Sequence[Any],
) -> dict[str, Any]:
    """Check feasibility and chromatic lower bound for a finite task family."""
    edges = conflict_edges(tasks)
    chi = chromatic_number(n, edges)
    is_feas = feasible(tasks, rho)
    width = len(set(rho))
    return {
        "vertices": n,
        "edge_count": len(edges),
        "chromatic_number": chi,
        "report_width": width,
        "feasible": is_feas,
        "meets_chromatic_lower_bound": (not is_feas) or (width >= chi),
    }
