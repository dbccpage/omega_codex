"""Guarded schedule topology and prefix safety poset properties.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def prefix_safe_schedule(schedule: Sequence[str], safe_prefixes: Sequence[str]) -> Outcome[bool]:
    for s in schedule:
        if s not in safe_prefixes:
            return Refused(RefusalCode.NOT_RETAINED, f"Schedule step {s} not in safe prefixes")
    return Accepted(True)
