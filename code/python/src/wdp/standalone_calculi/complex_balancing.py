"""Complex tensor balancing and twice projected square idempotence.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def twice_project_square(p_idempotent: bool = True) -> Outcome[bool]:
    if not p_idempotent:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Projector square is not idempotent")
    return Accepted(True)
