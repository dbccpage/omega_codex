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
class SkillLifecycleBindingV1:
    skill_id: str
    lifecycle_status: str
    source_role: str
    evaluation_receipt_refs: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _text(self.skill_id, "skill_id")
        if self.lifecycle_status not in LIFECYCLE_STATES:
            raise ValueError("unsupported skill lifecycle status")
        if self.source_role not in SOURCE_ROLES:
            raise ValueError("unsupported skill source role")
        refs = _tuple_text(self.evaluation_receipt_refs, "evaluation_receipt_refs")
        for ref in refs:
            _sha256(ref, "evaluation_receipt_ref")
        object.__setattr__(self, "evaluation_receipt_refs", refs)
        _authority_none(self.authority_effect)

    def to_dict(self) -> dict[str, Any]:
        return {
            "skill_id": self.skill_id,
            "lifecycle_status": self.lifecycle_status,
            "source_role": self.source_role,
            "evaluation_receipt_refs": list(self.evaluation_receipt_refs),
            "authority_effect": self.authority_effect,
        }
