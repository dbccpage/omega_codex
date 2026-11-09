"""Context reflection and relation coarsening monoid identity.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def reflection_monoid_identity(val: object) -> Outcome[object]:
    return Accepted(val)
