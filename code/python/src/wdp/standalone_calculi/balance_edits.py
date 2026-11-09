"""Balance preserving edits and gradient balanced cycle addition.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused, require_int

def cycle_add_balanced(cycle_sum: int) -> Outcome[bool]:
    val = require_int(cycle_sum, "cycle_sum")
    if val != 0:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Cycle sum is not balanced: {val}")
    return Accepted(True)
