"""Guarded chain transport and additive vector cancellation.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_vector

def add_vec_sub_vec_cancel(v1: Sequence[object], v2: Sequence[object]) -> Outcome[tuple[Fraction, ...]]:
    try:
        vec1 = require_vector(v1, "v1")
        vec2 = require_vector(v2, "v2")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    if len(vec1) != len(vec2):
        return Refused(RefusalCode.INVALID_INPUT, "Vector length mismatch")
    res = tuple((vec1[i] + vec2[i]) - vec2[i] for i in range(len(vec1)))
    return Accepted(res)
