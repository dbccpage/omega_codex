"""checkers.py — Exact mathematical checkers for Challenge C005.

Re-exports the native checks through omega_engine_pfp.infrastructure.adapters.rust_decode_checks.
AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_pfp.domain.bounded_contexts.verification.decode_controls.checkers import (
    CheckResult,
)
from omega_engine_pfp.infrastructure.adapters.rust_decode_checks import (
    verify_consistency_certificate,
    verify_cycle_repair,
)

__all__ = [
    "CheckResult",
    "verify_consistency_certificate",
    "verify_cycle_repair",
]
