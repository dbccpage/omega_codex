"""Proposal admission bridge and report fiber constancy.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def factorization_iff_fiber_constancy(f: Callable[[object], object], r: Callable[[object], object], domain: Sequence[object]) -> Outcome[bool]:
    fiber_map: dict[object, set[object]] = {}
    for x in domain:
        rx = r(x)
        fx = f(x)
        fiber_map.setdefault(rx, set()).add(fx)
        if len(fiber_map[rx]) > 1:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Function f not constant on fiber r={rx}")
    return Accepted(True)
