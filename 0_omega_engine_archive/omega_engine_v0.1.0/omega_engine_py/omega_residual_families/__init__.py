"""Typed residual-family accounting — Python twin of ``omega_residual_families``.

Surfaces
--------
1. **PROD-parity registry** (Rust crate mirror): ``ShapeSignature``,
   ``FamilyRegistry``, ``ResidualClassRecord``, wire class-id derivation,
   ``registry_hit_recurrence``.
2. **Legacy ground-state mirror** (CODA residual labels): ``ResidualFamilyId``,
   ``classify_residual`` — retained for existing callers; not a substitute for
   the hashed-shape registry.

AuthorityEffect: None throughout. Diagnostic only; mints no authority.
"""

from __future__ import annotations as annotations

from dataclasses import dataclass as dataclass
from enum import Enum as Enum
from typing import Dict as Dict, Optional as Optional

from omega_contract_core.kinds import AuthorityEffect as AuthorityEffect

from .record import Gamma2ClassId, Q1ClassId, ResidualClassRecord
from .recurrence import registry_hit_recurrence
from .registry import (
    FamilyConsultation,
    FamilyRegistry,
    RegistryWrite,
    RegistryWriteKind,
)
from .signature import ShapeSignature, ShapeSignatureError, shape_signature_from_parts
from .wire import (
    FamilyCollision,
    FamilyResolution,
    derive_gamma2_class_id_from_serialized,
    derive_q1_class_id_from_serialized,
    reconcile_verified,
    record_from_class_ids,
)


# ---------------------------------------------------------------------------
# Legacy ground-state surface (pre-parity stub)
# ---------------------------------------------------------------------------


class ResidualFamilyId(str, Enum):
    """Local mirror identifiers; these do not replace canonical Rust IDs."""

    GTTA_GROUND_STATE_UNLIFTED = "gtta.ground-state.unlifted.v1"


GROUND_STATE_RESIDUAL_SIGNATURE = "CODA-A-RESIDUAL-OBL-1-GROUND-STATE-UNLIFTED"


@dataclass(frozen=True)
class ResidualFamily:
    family_id: ResidualFamilyId
    name: str

    def __post_init__(self) -> None:
        if not isinstance(self.family_id, ResidualFamilyId):
            raise TypeError("family_id must be a ResidualFamilyId")
        if not self.name:
            raise ValueError("residual family name must be non-empty")


@dataclass(frozen=True)
class ResidualRecord:
    family_id: ResidualFamilyId
    signature: str
    status: str = "BLOCKED_ANOMALON_RESIDUAL"
    authority_effect: AuthorityEffect = AuthorityEffect.None_

    def __post_init__(self) -> None:
        if not isinstance(self.family_id, ResidualFamilyId):
            raise TypeError("family_id must be a ResidualFamilyId")
        if self.authority_effect is not AuthorityEffect.None_:
            raise ValueError("residual records must carry AuthorityEffect::None")
        if self.status != "BLOCKED_ANOMALON_RESIDUAL":
            raise ValueError("an unlifted residual must remain blocked")


def classify_residual(signature: str) -> ResidualRecord:
    if signature == GROUND_STATE_RESIDUAL_SIGNATURE:
        return ResidualRecord(
            family_id=ResidualFamilyId.GTTA_GROUND_STATE_UNLIFTED,
            signature=signature,
        )
    raise ValueError(f"unregistered residual signature: {signature}")


class ResidualRegistry:
    """Fail-closed registry that preserves the first typed family binding."""

    def __init__(self) -> None:
        self.families: Dict[ResidualFamilyId, ResidualFamily] = {}

    def register(self, family: ResidualFamily) -> None:
        if not isinstance(family, ResidualFamily):
            raise TypeError("registry accepts ResidualFamily values only")
        if family.family_id in self.families:
            raise ValueError(f"residual family already registered: {family.family_id}")
        self.families[family.family_id] = family

    def get(self, family_id: ResidualFamilyId) -> Optional[ResidualFamily]:
        if not isinstance(family_id, ResidualFamilyId):
            raise TypeError("family_id must be a ResidualFamilyId")
        return self.families.get(family_id)


__all__ = [
    # PROD-parity registry
    "ShapeSignature",
    "ShapeSignatureError",
    "shape_signature_from_parts",
    "Q1ClassId",
    "Gamma2ClassId",
    "ResidualClassRecord",
    "FamilyRegistry",
    "FamilyConsultation",
    "RegistryWrite",
    "RegistryWriteKind",
    "registry_hit_recurrence",
    "derive_q1_class_id_from_serialized",
    "derive_gamma2_class_id_from_serialized",
    "reconcile_verified",
    "record_from_class_ids",
    "FamilyResolution",
    "FamilyCollision",
    # Legacy ground-state
    "ResidualFamilyId",
    "ResidualFamily",
    "ResidualRecord",
    "ResidualRegistry",
    "GROUND_STATE_RESIDUAL_SIGNATURE",
    "classify_residual",
]
