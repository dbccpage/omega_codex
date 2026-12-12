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
from .catalog_v2_support import (
    LIFECYCLE_STATES,
    SCHEMA_ESTATE_CATALOG_V2,
    SOURCE_ROLES,
    _authority_none,
    _integer,
    _sha256,
    _text,
    _tuple_text,
    canonical_json_bytes,
)


@dataclass(frozen=True)
class DeclaredSubstitutionBindingV1:
    """Digest-bearing witness for one validated operadic substitution."""

    outer_id: str
    slot: int
    inner_id: str
    normalized_term_id: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _text(self.outer_id, "outer_id")
        _integer(self.slot, "slot")
        _text(self.inner_id, "inner_id")
        _sha256(self.normalized_term_id, "normalized_term_id")
        _authority_none(self.authority_effect)

    @property
    def key(self) -> tuple[str, int, str]:
        return (self.outer_id, self.slot, self.inner_id)

    def to_dict(self) -> dict[str, Any]:
        return {
            "outer_id": self.outer_id,
            "slot": self.slot,
            "inner_id": self.inner_id,
            "normalized_term_id": self.normalized_term_id,
            "authority_effect": self.authority_effect,
        }
