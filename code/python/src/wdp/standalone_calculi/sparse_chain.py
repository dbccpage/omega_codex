"""Sparse chain transport bounds and geometric balance invariants.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def geometric_sum_balance(ratio: object, n: int) -> Outcome[Fraction]:
    r = require_fraction(ratio, "ratio")
    if r == 1:
        return Accepted(Fraction(n, 1))
    # (1 - r^n) / (1 - r)
    val = (Fraction(1, 1) - (r ** n)) / (Fraction(1, 1) - r)
    return Accepted(val)
