"""
--- yaml
title: omega_factory_interfaces_types
file_name: types.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
invariance_level: Tier 3
logic_system: EPIC-ORT-OEARS-SCALE-004 / S1 shared factory interface types
substrate: Python
---

Shared constants and carriers for factory interfaces.

AuthorityEffect: None. Types do not mint authority.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Final, List, Mapping, Sequence

AUTHORITY_EFFECT: Final[str] = "None"
SCHEMA_VERSION: Final[str] = "omega.factory_interfaces.v0"
SPRINT: Final[str] = "sprint_ort_oears_scale_004_s1"
PACKAGE_NAME: Final[str] = "omega_factory_interfaces"

# Explicit open residuals for this epic slice (not claim of closed work).
RESIDUAL_RS_TWINS_OPEN: Final[str] = "OEARS-SCALE-004-RS-TWINS-OPEN"
RESIDUAL_PIPELINE_SKELETON_OPEN: Final[str] = "OEARS-SCALE-004-PIPELINE-SKELETON-OPEN"
RESIDUAL_REMAINING_INTERFACES_OPEN: Final[str] = (
    "OEARS-SCALE-004-ENGINE-RUNTIME-NARRATIVE-TERMINALIZER-REPLAYER-PROPOSAL-OPEN"
)

S1_RESIDUAL_OPEN_IDS: Final[tuple[str, ...]] = (
    RESIDUAL_RS_TWINS_OPEN,
    RESIDUAL_PIPELINE_SKELETON_OPEN,
    RESIDUAL_REMAINING_INTERFACES_OPEN,
)


class FactoryInterfaceError(ValueError):
    """Illegal factory interface operation or invariant breach."""


def assert_authority_none(
    authority_effect: str,
    *,
    claims_global_green: bool = False,
) -> None:
    """Hard-fail if a surface claims authority or GlobalGreen."""
    if authority_effect != AUTHORITY_EFFECT:
        raise FactoryInterfaceError(
            f"authority_effect must be {AUTHORITY_EFFECT!r}; got {authority_effect!r}"
        )
    if claims_global_green:
        raise FactoryInterfaceError("claims_global_green must be False")


@dataclass(frozen=True)
class InterfaceReceipt:
    """Thin receipt envelope shared by pipeline / operator / evaluator stubs."""

    interface_id: str
    surface: str
    status: str
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    notes: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT
    package: str = PACKAGE_NAME
    payload: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect,
            claims_global_green=self.claims_global_green,
        )
        if not self.interface_id.strip():
            raise FactoryInterfaceError("interface_id required")
        if not self.surface.strip():
            raise FactoryInterfaceError("surface required")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "package": self.package,
            "sprint": self.sprint,
            "interface_id": self.interface_id,
            "surface": self.surface,
            "status": self.status,
            "residual_open_ids": list(self.residual_open_ids),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "payload": dict(self.payload),
            "law": (
                "Factory interfaces are diagnostic PROTO stubs; "
                "AuthorityEffect None; no auto-apply; no GlobalGreen"
            ),
        }


def merge_residual_ids(*groups: Sequence[str]) -> tuple[str, ...]:
    """Stable unique residual id merge (order: first-seen)."""
    seen: set[str] = set()
    out: List[str] = []
    for group in groups:
        for rid in group:
            key = rid.strip()
            if not key or key in seen:
                continue
            seen.add(key)
            out.append(key)
    return tuple(out)
