"""Finite routing and closed channel stationary fixed points.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def fixed_point_stationary(state: Sequence[object]) -> Outcome[tuple[Fraction, ...]]:
    s = [require_fraction(x, "state") for x in state]
    return Accepted(tuple(s))
