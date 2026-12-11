"""Transitional delegator for PfpIngress domain service.

AuthorityEffect: None.

Canonical domain service: ``omega_engine_pfp.domain.services.pfp_ingress``
"""

from __future__ import annotations

from omega_engine_pfp.domain.services.pfp_ingress import (
    MAX_JSON_DEPTH,
    MAX_REPLY_BYTES,
    is_integer,
    strict_json,
    unique_pairs,
)

__all__ = [
    "MAX_JSON_DEPTH",
    "MAX_REPLY_BYTES",
    "is_integer",
    "strict_json",
    "unique_pairs",
]
