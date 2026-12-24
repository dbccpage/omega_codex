"""
--- yaml
title: omega_factory_interfaces_replayer
file_name: replayer.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
logic_system: EPIC-ORT-OEARS-SCALE-004 / S3 replayer
substrate: Python
---

Replay from frozen snapshot / tape. AuthorityEffect None. No mutation.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Protocol, runtime_checkable

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
)

INTERFACE_ID = "replayer"


@dataclass(frozen=True)
class ReplayRequest:
    snapshot_id: str
    tape_hash: str
    mutate: bool = False

    def __post_init__(self) -> None:
        if not self.snapshot_id.strip():
            raise FactoryInterfaceError("snapshot_id required")
        if len(self.tape_hash) != 64:
            raise FactoryInterfaceError("tape_hash must be 64-char hex")
        if self.mutate:
            raise FactoryInterfaceError(
                "replayer must not mutate package (mutate=False required)"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "snapshot_id": self.snapshot_id,
            "tape_hash": self.tape_hash,
            "mutate": self.mutate,
        }


@dataclass(frozen=True)
class ReplayResult:
    request: ReplayRequest
    status: str  # PLANNED | MATCHED | DIVERGED | REFUSED
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect, claims_global_green=self.claims_global_green
        )
        allowed = {"PLANNED", "MATCHED", "DIVERGED", "REFUSED"}
        if self.status not in allowed:
            raise FactoryInterfaceError(f"bad replay status {self.status!r}")

    def to_dict(self) -> dict[str, Any]:
        return {
            "request": self.request.to_dict(),
            "status": self.status,
            "residual_open_ids": list(self.residual_open_ids),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
        }


@runtime_checkable
class FactoryReplayer(Protocol):
    def plan(self, request: ReplayRequest) -> ReplayResult: ...

    def describe(self) -> InterfaceReceipt: ...


class StaticReplayer:
    def plan(self, request: ReplayRequest) -> ReplayResult:
        return ReplayResult(
            request=request,
            status="PLANNED",
            residual_open_ids=("OEARS-SCALE-004-REPLAYER-PLAN-ONLY",),
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticReplayer",
            status="STUB_READY",
            residual_open_ids=("OEARS-SCALE-004-REPLAYER-PLAN-ONLY",),
            notes=("Plan-only; no I/O; no mutate",),
        )
