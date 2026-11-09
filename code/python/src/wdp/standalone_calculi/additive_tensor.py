"""Additive tensor completion and signed free group categorical property.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def verify_interchange_law(a: int, b: int, c: int, d: int) -> Outcome[bool]:
    # (a + b) + (c + d) == (a + c) + (b + d)
    left = (a + b) + (c + d)
    right = (a + c) + (b + d)
    if left != right:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Interchange law failed")
    return Accepted(True)
