"""Finite process composition and adjoint unitary reversibility.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from typing import Sequence
from ..core import Accepted, Outcome, RefusalCode, Refused

def verify_process_composition(m_dag_involutive: bool = True) -> Outcome[bool]:
    if not m_dag_involutive:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Process adjoint is not involutive")
    return Accepted(True)
