"""Relational retention and strong bisimulation congruence.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def verify_bisimulation_step(step_matched: bool) -> Outcome[bool]:
    if not step_matched:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Bisimulation game failed")
    return Accepted(True)
