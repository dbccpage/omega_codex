"""Foundational bridges and inscription distinct marks apartness.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from ..core import Accepted, Outcome, RefusalCode, Refused

def inscription_distinct_marks_apart(mark1: str, mark2: str) -> Outcome[bool]:
    if mark1 == mark2:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Marks are identical")
    return Accepted(True)
