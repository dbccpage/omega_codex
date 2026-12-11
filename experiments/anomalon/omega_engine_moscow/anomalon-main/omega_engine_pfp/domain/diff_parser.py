"""Transitional delegator for DiffParser domain service.

AuthorityEffect: None.

Canonical domain service: ``omega_engine_pfp.domain.services.diff_parser``
"""

from __future__ import annotations

from omega_engine_pfp.domain.services.diff_parser import (
    DiffParseResult,
    is_path_contained_in_root,
    parse_unified_diff,
)

__all__ = [
    "DiffParseResult",
    "is_path_contained_in_root",
    "parse_unified_diff",
]
