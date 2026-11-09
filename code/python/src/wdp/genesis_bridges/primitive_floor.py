"""Primitive admission floor and subsingleton cut refusal.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations
from ..core import Accepted, Outcome, RefusalCode, Refused

def endpoints_apart(u: object, v: object) -> Outcome[bool]:
    if u == v:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Endpoints coincide (no cut on subsingleton)")
    return Accepted(True)
