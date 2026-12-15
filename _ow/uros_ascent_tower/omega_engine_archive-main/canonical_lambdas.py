"""
--- yaml
title: canonical_lambdas
file_name: canonical_lambdas.py
file_location: anomalon_kernel/domain/governance/
status: Mature
invariance_level: Tier 0
logic_system: Canonical subset for meta use (autopoetic)
substrate: Python
---

CANONICAL LAMBDAS FOR META USE
==============================

Single source of truth for which lambdas are "real" and invokable by meta layers
and autopoetic processes. Append only; deprecate by adding a deprecated flag later if needed.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import FrozenSet, Sequence, Tuple

__all__ = [
    "CANONICAL_IDS",
    "CanonicalEntry",
    "filter_canonical",
    "get_canonical_set",
    "is_canonical",
]


@dataclass(frozen=True)
class CanonicalEntry:
    """One canonical lambda: id, tier, symbol, role."""

    id: str
    tier: int
    symbol: str
    role: str


# Static table for routing/display. Single source; CANONICAL_IDS derived from it.
_CANONICAL_TABLE: Tuple[CanonicalEntry, ...] = (
    # Tier 1 — Sevenfold Engine (series)
    CanonicalEntry("lambda-001", 1, "Lambda_power", "Radius of convergence, power series"),
    CanonicalEntry("lambda-002", 1, "Lambda_integral", "Integral test"),
    CanonicalEntry("lambda-003", 1, "Lambda_diff", "Term-by-term differentiation"),
    CanonicalEntry("lambda-004", 1, "Lambda_integral_expr", "Structural integration"),
    # Tier 7 / 11 — Pedagogy
    CanonicalEntry("lambda-051", 7, "Lambda_scaffold", "ZPD scaffolding"),
    CanonicalEntry("lambda-054", 7, "Lambda_spiral", "Spiral curriculum"),
    CanonicalEntry("lambda-116", 10, "Lambda_RUSCI_style", "Explanatory mode"),
    CanonicalEntry("lambda-137", 11, "Lambda_RUPED_curriculum", "Russian curriculum"),
)

CANONICAL_IDS: FrozenSet[str] = frozenset(e.id for e in _CANONICAL_TABLE)


def get_canonical_set() -> Tuple[CanonicalEntry, ...]:
    """Return full canonical entries for routing/display."""
    return _CANONICAL_TABLE


def is_canonical(lambda_id: str) -> bool:
    """True iff the lambda is in the canonical set for meta use."""
    return (lambda_id or "").strip() in CANONICAL_IDS


def filter_canonical(lambda_ids: Sequence[str]) -> Tuple[str, ...]:
    """Return only those lambda_ids that are in the canonical set (for routing / autopoetic use)."""
    return tuple(x for x in lambda_ids if is_canonical((x or "").strip()))
