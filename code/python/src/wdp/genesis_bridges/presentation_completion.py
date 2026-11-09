"""Presentation completion and relative control continuous recovery.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def relative_control_fiber_constant(query_fn: Callable[[object], object], points: Sequence[object]) -> Outcome[bool]:
    vals = set(query_fn(p) for p in points)
    if len(vals) > 1:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Query is not fiber constant")
    return Accepted(True)
