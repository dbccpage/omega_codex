"""Component completion and rational square root bisection invariants.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def bisection_step(low: object, high: object, target: object = Fraction(2, 1)) -> Outcome[tuple[Fraction, Fraction]]:
    l = require_fraction(low, "low")
    h = require_fraction(high, "high")
    t = require_fraction(target, "target")
    mid = (l + h) / 2
    if mid * mid < t:
        return Accepted((mid, h))
    else:
        return Accepted((l, mid))
