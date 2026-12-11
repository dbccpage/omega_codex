"""Profiles and the declared sense of internal separability.

Independently written; not proved equivalent to 19L57G1 observe.py.
"""

from __future__ import annotations

from itertools import product
from typing import Iterator, Optional

from .kernel import Inst, Pair, Regime

Slot = Optional[int]
Context = tuple[int, tuple[Slot, ...]]


def slot_tuples(arity: int, n_data: int) -> Iterator[tuple[Slot, ...]]:
    options: list[Slot] = [None] + list(range(n_data))
    yield from product(options, repeat=arity)


def contexts(r: Regime) -> tuple[Context, ...]:
    out: list[Context] = []
    for f, arity in enumerate(r.forms):
        for slots in slot_tuples(arity, r.n_data()):
            if any(s is None for s in slots):
                out.append((f, slots))
    return tuple(out)


def plug(c: Context, d: int) -> Inst:
    f, slots = c
    return (f, tuple(d if s is None else s for s in slots))


def derivable(r: Regime, inst: Inst) -> bool:
    return inst[0] in r.rules or inst in r.insts


def profile(r: Regime, d: int) -> frozenset[Context]:
    return frozenset(c for c in contexts(r) if derivable(r, plug(c, d)))


def profiles(r: Regime) -> tuple[frozenset[Context], ...]:
    ctxs = contexts(r)
    return tuple(frozenset(c for c in ctxs if derivable(r, plug(c, d))) for d in range(r.n_data()))


def separable(r: Regime, i: int, j: int) -> bool:
    return profile(r, i) != profile(r, j)


def collapsed_pairs(r: Regime) -> tuple[Pair, ...]:
    n = r.n_data()
    out: list[Pair] = []
    for i in range(n):
        for j in range(i + 1, n):
            if not separable(r, i, j):
                out.append((i, j))
    return tuple(out)


def witness(r: Regime, i: int, j: int) -> Optional[Context]:
    for c in contexts(r):
        if derivable(r, plug(c, i)) != derivable(r, plug(c, j)):
            return c
    return None
