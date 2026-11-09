"""Generative history compression and typed path monoid replay.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def verify_path_monoid_assoc(path_a: Sequence[str], path_b: Sequence[str], path_c: Sequence[str]) -> Outcome[bool]:
    left = tuple(list(path_a) + list(path_b)) + tuple(path_c)
    right = tuple(path_a) + tuple(list(path_b) + list(path_c))
    if left != right:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Path composition is not associative")
    return Accepted(True)
