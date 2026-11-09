"""Observer descent and separated presheaf report gluing.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def glued_report_unique(is_separated: bool, has_solution: bool) -> Outcome[bool]:
    if not (is_separated and has_solution):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Report gluing failed existence or uniqueness")
    return Accepted(True)
