"""Transitional delegator for survivor_dedup domain service.

AuthorityEffect: None.

Canonical domain service: ``omega_engine_pfp.domain.services.survivor_dedup``
"""

from __future__ import annotations

from omega_engine_pfp.domain.services.survivor_dedup import (
    dedup_transform_survivors,
    dedup_transform_survivors_safe,
)

__all__ = ["dedup_transform_survivors", "dedup_transform_survivors_safe"]
