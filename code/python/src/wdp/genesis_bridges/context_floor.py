"""Primitive context floor and requirement edge mask inhabitation.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def mask_plugs_to_tuple(mask: Sequence[int], values: Sequence[object]) -> Outcome[tuple[object, ...]]:
    if len(mask) != len(values):
        return Refused(RefusalCode.INVALID_INPUT, "Mask and values dimension mismatch")
    res = [values[i] for i, m in enumerate(mask) if m == 1]
    return Accepted(tuple(res))
