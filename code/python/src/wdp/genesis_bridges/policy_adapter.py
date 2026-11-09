"""Policy observer adapter and fiber lower bound reindexing.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def infimum_reindex_iff(costs: Sequence[object]) -> Outcome[Fraction]:
    try:
        c_list = [require_fraction(c, "cost") for c in costs]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    if len(c_list) == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Costs cannot be empty")
    return Accepted(min(c_list))
