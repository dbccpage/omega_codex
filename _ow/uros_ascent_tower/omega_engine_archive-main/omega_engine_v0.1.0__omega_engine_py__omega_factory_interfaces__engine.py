"""
--- yaml
title: omega_factory_interfaces_engine
file_name: engine.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
logic_system: EPIC-ORT-OEARS-SCALE-004 / thin engine slot
substrate: Python
---

Deterministic computation engine slot (no authority). Thin stub only.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Protocol, runtime_checkable

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
)

INTERFACE_ID = "engine"


@dataclass(frozen=True)
class EngineSlot:
    engine_id: str
    kind: str = "deterministic"
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect, claims_global_green=self.claims_global_green
        )
        if not self.engine_id.strip():
            raise FactoryInterfaceError("engine_id required")

    def to_dict(self) -> dict[str, Any]:
        return {
            "engine_id": self.engine_id,
            "kind": self.kind,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
        }


@runtime_checkable
class FactoryEngine(Protocol):
    def describe_slot(self) -> EngineSlot: ...


class StaticEngine:
    def __init__(self, engine_id: str = "factory_static_engine") -> None:
        self._slot = EngineSlot(engine_id=engine_id)

    def describe_slot(self) -> EngineSlot:
        return self._slot

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticEngine",
            status="STUB_READY",
            residual_open_ids=(),
            notes=("Thin engine slot; not omega_engines reimplementation",),
            payload=self._slot.to_dict(),
        )
