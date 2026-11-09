"""Faithful representation and exhaustive solution discovery.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def solution_iff_certificate(certificate_valid: bool) -> Outcome[bool]:
    if not certificate_valid:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Invalid solution certificate")
    return Accepted(True)
