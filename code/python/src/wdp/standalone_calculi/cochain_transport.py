"""Cochain transport and retraction reflected repair squares.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def composed_repair_square(square_commutes: bool = True) -> Outcome[bool]:
    if not square_commutes:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Repair square fails to commute")
    return Accepted(True)
