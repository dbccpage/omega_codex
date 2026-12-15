"""Constants and validation helpers for governance digest and apply.

AuthorityEffect: None.
"""

from __future__ import annotations

import re

# Pattern files must carry every one of these frontmatter keys.
REQUIRED_FRONTMATTER: tuple[str, ...] = (
    "pattern_id",
    "name",
    "category",
    "operad_type",
    "operad_source_colours",
    "operad_target_colour",
    "operad_arity",
    "operad_residual",
    "dual_pattern",
    "language",
    "authority_effect",
)

KNOWN_LOCATOR_MODES: frozenset[str] = frozenset({"replace", "insert_before", "insert_after"})
KNOWN_OUTCOME_STATUSES: frozenset[str] = frozenset({"applied", "partial", "failed"})

_SHA256_PATTERN = re.compile(r"^[0-9a-fA-F]{64}$")


def is_valid_sha256(val: str) -> bool:
    """Return True if val is a 64-character hexadecimal SHA-256 digest."""
    return isinstance(val, str) and bool(_SHA256_PATTERN.fullmatch(val))


def validate_sha256(val: str, field_name: str) -> None:
    """Raise ValueError if val is not a valid 64-character hex SHA-256 digest."""
    if not is_valid_sha256(val):
        raise ValueError(
            f"{field_name} must be a valid 64-character hex SHA-256 digest, got {val!r}"
        )
