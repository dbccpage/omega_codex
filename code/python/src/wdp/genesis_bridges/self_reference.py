"""Self-reference bridges and linked report fiber factorization.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def linked_report_available(reports: Sequence[object]) -> Outcome[bool]:
    if len(reports) == 0:
        return Refused(RefusalCode.NOT_RETAINED, "No linked reports available")
    return Accepted(True)
