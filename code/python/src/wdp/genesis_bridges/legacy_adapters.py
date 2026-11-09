"""Legacy observer adapters and repair invariance annihilation.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def repair_invariance_annihilation(packets: Sequence[int]) -> Outcome[bool]:
    try:
        p_list = [require_int(p, "p") for p in packets]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    return Accepted(sum(p_list) == 0)
