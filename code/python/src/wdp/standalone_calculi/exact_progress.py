"""Exact progress quotient and fiber-constant operation criteria.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Callable, Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def exact_quotient_exists_iff(fiber_constant: bool) -> Outcome[bool]:
    if not fiber_constant:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Operation is not fiber-constant")
    return Accepted(True)
