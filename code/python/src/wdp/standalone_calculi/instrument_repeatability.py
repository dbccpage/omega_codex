"""Instrument repeatability and nonnegative matrix trace numerator.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def norm_numerator_zero_iff(terms: Sequence[object]) -> Outcome[bool]:
    t = [require_fraction(x, "term") for x in terms]
    all_zero = all(x == 0 for x in t)
    sum_zero = (sum(t, Fraction(0, 1)) == 0)
    return Accepted(all_zero == sum_zero)
