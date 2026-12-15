"""Registry-exercise accounting (mirror of ``recurrence.rs``).

``registry_hit_recurrence`` counts distinct shape keys with ``hits >= 2``.
NOT a Phi₁ measurement.

AuthorityEffect: None.
"""

from __future__ import annotations

from .registry import FamilyRegistry


def registry_hit_recurrence(reg: FamilyRegistry) -> int:
    return sum(1 for rec in reg.iter_records() if rec.hits >= 2)
