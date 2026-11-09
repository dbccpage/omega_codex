"""Meron thermodynamic limit constants and Kotecky-Preiss bounds.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def s1_denominator(d: object) -> Outcome[Fraction]:
    denom = require_fraction(d, "d")
    if denom == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Denominator cannot be zero")
    return Accepted(Fraction(1, 1) / denom)
