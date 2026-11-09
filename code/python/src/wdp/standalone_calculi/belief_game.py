"""Belief game quotient and greatest stable relation budget transport.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def budget_transport(budgets: Sequence[object], spent: object) -> Outcome[Fraction]:
    b_list = [require_fraction(b, "budget") for b in budgets]
    s_val = require_fraction(spent, "spent")
    tot = sum(b_list, Fraction(0, 1))
    if s_val > tot:
        return Refused(RefusalCode.BUDGET_EXHAUSTED, "Budget depleted")
    return Accepted(tot - s_val)
