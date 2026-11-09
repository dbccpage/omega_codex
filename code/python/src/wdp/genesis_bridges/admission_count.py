"""Admission count aggregate laws and horizon mass monotonicity.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def every_step_mass_monotone(counts: Sequence[int]) -> Outcome[bool]:
    try:
        c_list = [require_int(c, "count") for c in counts]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))
    for i in range(len(c_list) - 1):
        if c_list[i + 1] < c_list[i]:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Mass failed monotonicity")
    return Accepted(True)
