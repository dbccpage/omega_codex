"""Certified progress and rational upper-lower ranked reachability.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def verify_ranked_progress(ranks: Sequence[int]) -> Outcome[bool]:
    r = [require_int(x, "rank") for x in ranks]
    for i in range(len(r) - 1):
        if r[i + 1] <= r[i]:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Rank does not strictly decrease")
    return Accepted(True)
