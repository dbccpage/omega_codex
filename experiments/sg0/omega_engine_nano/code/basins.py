"""Basin rotation policy; deterministic and checked before every model call."""
from __future__ import annotations
from collections.abc import Sequence
from .records import Basin

DEFAULT_CYCLE = (Basin.SYMBOL_GAME, Basin.ANTIBODY, Basin.OPERAD, Basin.CROSS_EXAMINATION)

def validate_basin_streak(history: Sequence[Basin], proposed: Basin, max_consecutive: int = 3) -> None:
    streak = 0
    for basin in reversed(history):
        if basin != proposed:
            break
        streak += 1
    if streak >= max_consecutive:
        raise ValueError(f"basin {proposed.value!r} already has {streak} consecutive calls; rotate basin")

def next_basin(history: Sequence[Basin], cycle: Sequence[Basin] = DEFAULT_CYCLE) -> Basin:
    if not cycle:
        raise ValueError("basin cycle cannot be empty")
    if not history:
        return cycle[0]
    last = history[-1]
    start = (cycle.index(last) + 1) % len(cycle) if last in cycle else 0
    for offset in range(len(cycle)):
        candidate = cycle[(start + offset) % len(cycle)]
        try:
            validate_basin_streak(history, candidate)
        except ValueError:
            continue
        return candidate
    raise ValueError("no basin is eligible under the consecutive-call limit")
