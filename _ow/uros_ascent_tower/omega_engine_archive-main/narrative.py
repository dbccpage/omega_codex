"""
--- yaml
title: omega_factory_interfaces_narrative
file_name: narrative.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
logic_system: EPIC-ORT-OEARS-SCALE-004 / thin narrative
substrate: Python
---

Residual-honest prose emission (diagnostic only). AuthorityEffect None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Sequence

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
)

INTERFACE_ID = "narrative"


@dataclass(frozen=True)
class NarrativeEmission:
    narrative_id: str
    text: str
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    diagnostic_only: bool = True

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect, claims_global_green=self.claims_global_green
        )
        if not self.narrative_id.strip():
            raise FactoryInterfaceError("narrative_id required")
        if not self.diagnostic_only:
            raise FactoryInterfaceError("narrative must be diagnostic_only=True")

    def to_dict(self) -> dict[str, Any]:
        return {
            "narrative_id": self.narrative_id,
            "text": self.text,
            "residual_open_ids": list(self.residual_open_ids),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "diagnostic_only": self.diagnostic_only,
        }


class StaticNarrative:
    def emit(
        self,
        narrative_id: str,
        text: str,
        *,
        residual_open_ids: Sequence[str] = (),
    ) -> NarrativeEmission:
        return NarrativeEmission(
            narrative_id=narrative_id,
            text=text,
            residual_open_ids=tuple(residual_open_ids),
            diagnostic_only=True,
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticNarrative",
            status="STUB_READY",
            residual_open_ids=(),
            notes=("Diagnostic prose only; not claim promotion",),
        )
