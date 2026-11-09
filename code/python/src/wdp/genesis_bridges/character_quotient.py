"""Protected character quotient and double annihilator inclusion.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def subgroup_le_double_annihilator(subgroup: Sequence[int], ambient: Sequence[int]) -> Outcome[bool]:
    s_set = set(subgroup)
    a_set = set(ambient)
    if not s_set.issubset(a_set):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Subgroup is not a subset of ambient group")
    return Accepted(True)
