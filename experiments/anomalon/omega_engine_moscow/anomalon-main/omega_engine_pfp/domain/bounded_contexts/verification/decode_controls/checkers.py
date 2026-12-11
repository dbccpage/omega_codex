"""checkers.py — the C005 check outcome.

The consistency, cycle-repair and answer-shape checks are decided by the native
host (``omega_certifiers::c005_decode_checks``); the infrastructure adapter
``omega_engine_pfp.infrastructure.adapters.rust_decode_checks`` calls them and
returns this value.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class CheckResult:
    is_valid: bool
    is_optimal: bool
    calculated_cost: int | None
    error_message: str | None


__all__ = ["CheckResult"]
