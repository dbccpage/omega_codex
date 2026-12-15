"""
--- yaml
title: omega_factory_interfaces_runtime
file_name: runtime.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
logic_system: EPIC-ORT-OEARS-SCALE-004 / thin runtime context
substrate: Python
---

Host-owned run context (job id, tape, budget handles). Thin stub only.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping, Optional

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
)

INTERFACE_ID = "runtime"


@dataclass(frozen=True)
class RuntimeContext:
    job_id: str
    tape_id: str = ""
    budget_handle: str = ""
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    meta: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect, claims_global_green=self.claims_global_green
        )
        if not self.job_id.strip():
            raise FactoryInterfaceError("job_id required")

    def to_dict(self) -> dict[str, Any]:
        return {
            "job_id": self.job_id,
            "tape_id": self.tape_id,
            "budget_handle": self.budget_handle,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "meta": dict(self.meta),
        }


class StaticRuntime:
    def bind(
        self,
        job_id: str,
        *,
        tape_id: str = "",
        budget_handle: str = "",
        meta: Optional[Mapping[str, Any]] = None,
    ) -> RuntimeContext:
        return RuntimeContext(
            job_id=job_id,
            tape_id=tape_id,
            budget_handle=budget_handle,
            meta=dict(meta or {}),
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticRuntime",
            status="STUB_READY",
            residual_open_ids=(),
            notes=("Thin runtime context; host owns real job store",),
        )
