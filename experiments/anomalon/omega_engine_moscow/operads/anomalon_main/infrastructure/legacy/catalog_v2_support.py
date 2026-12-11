from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any
from .models import (
    DECLARATION_STRICT_EXPLICIT,
    CatalogAntiSkillRefV1,
    EstateCatalogSnapshotV1,
    SkillOperationV1,
)

SCHEMA_ESTATE_CATALOG_V2 = "omega.was.estate_catalog.v2"
LIFECYCLE_STATES = frozenset({"DRAFT", "TYPED", "BOUND", "TESTED", "COMPOSABLE", "ADMITTED"})
SOURCE_ROLES = frozenset({"LEGACY_CURRENT", "SHADOW", "COMPATIBILITY"})


def _text(value: Any, label: str, *, nonempty: bool = True) -> str:
    if type(value) is not str:
        raise TypeError(f"{label} must be an exact str")
    if nonempty and (not value):
        raise ValueError(f"{label} must not be empty")
    if len(value.encode("utf-8")) > 16384:
        raise ValueError(f"{label} exceeds the 16384-byte bound")
    return value


def _integer(value: Any, label: str, *, minimum: int = 0) -> int:
    if type(value) is not int:
        raise TypeError(f"{label} must be an exact int")
    if value < minimum:
        raise ValueError(f"{label} must be >= {minimum}")
    return value


def _tuple_text(value: Sequence[str], label: str) -> tuple[str, ...]:
    if type(value) not in (tuple, list):
        raise TypeError(f"{label} must be an exact tuple or list")
    if len(value) > 256:
        raise ValueError(f"{label} exceeds the 256-item bound")
    result = tuple((_text(item, f"{label}[]") for item in value))
    if len(set(result)) != len(result):
        raise ValueError(f"{label} must not contain duplicates")
    return result


def _sha256(value: Any, label: str) -> str:
    text = _text(value, label)
    if len(text) != 71 or not text.startswith("sha256:"):
        raise ValueError(f"{label} must be sha256:<64 lowercase hex>")
    try:
        int(text[7:], 16)
    except ValueError as exc:
        raise ValueError(f"{label} must be sha256:<64 lowercase hex>") from exc
    if text.lower() != text:
        raise ValueError(f"{label} must use lowercase hex")
    return text


def _authority_none(value: Any) -> str:
    if value != "None":
        raise ValueError("authority_effect must be None")
    return "None"


def canonical_json_bytes(value: Mapping[str, Any]) -> bytes:
    """Return the single canonical JSON encoding used for V2 identities."""
    return json.dumps(
        value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode("utf-8")


_EXPORTS = [
    "LIFECYCLE_STATES",
    "SCHEMA_ESTATE_CATALOG_V2",
    "SOURCE_ROLES",
    "DeclaredSubstitutionBindingV1",
    "EstateCatalogV2",
    "InstructionAtomBindingV1",
    "MetaSkillBindingV1",
    "NodeAssignmentV1",
    "SkillFamilyBindingV1",
    "SkillLifecycleBindingV1",
    "SourceSpanV1",
    "canonical_json_bytes",
]
