"""Source-25 pair transport and partial run formula preservation.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_fraction

def verify_source25_transport(terms: Sequence[object]) -> Outcome[Fraction]:
    try:
        t_list = [require_fraction(t, "term") for t in terms]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    return Accepted(sum(t_list, Fraction(0, 1)))
