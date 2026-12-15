"""
--- yaml
title: omega_factory_interfaces_terminalizer
file_name: terminalizer.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
logic_system: EPIC-ORT-OEARS-SCALE-004 / S3 terminalizer
substrate: Python
---

Terminal receipt + residual open set. AuthorityEffect None. Not promotion.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Protocol, Sequence, runtime_checkable

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
)

INTERFACE_ID = "terminalizer"


@dataclass(frozen=True)
class TerminalReceipt:
    run_id: str
    status: str  # OPEN | CLOSED_WITH_RESIDUALS | REFUSED
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    notes: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    promotes: bool = False

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect, claims_global_green=self.claims_global_green
        )
        if not self.run_id.strip():
            raise FactoryInterfaceError("run_id required")
        allowed = {"OPEN", "CLOSED_WITH_RESIDUALS", "REFUSED"}
        if self.status not in allowed:
            raise FactoryInterfaceError(f"bad terminal status {self.status!r}")
        if self.status == "CLOSED_WITH_RESIDUALS" and not self.residual_open_ids:
            raise FactoryInterfaceError(
                "CLOSED_WITH_RESIDUALS requires non-empty residual_open_ids"
            )
        if self.promotes:
            raise FactoryInterfaceError("terminalizer must not promote")

    def to_dict(self) -> dict[str, Any]:
        return {
            "run_id": self.run_id,
            "status": self.status,
            "residual_open_ids": list(self.residual_open_ids),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "promotes": self.promotes,
        }


@runtime_checkable
class FactoryTerminalizer(Protocol):
    def terminalize(
        self,
        run_id: str,
        *,
        residual_open_ids: Sequence[str] = (),
        notes: Sequence[str] = (),
    ) -> TerminalReceipt: ...

    def describe(self) -> InterfaceReceipt: ...


class StaticTerminalizer:
    """Emit residual-honest terminal receipt; never promotes."""

    def terminalize(
        self,
        run_id: str,
        *,
        residual_open_ids: Sequence[str] = (),
        notes: Sequence[str] = (),
        status: str = "",
    ) -> TerminalReceipt:
        res = tuple(r for r in residual_open_ids if r.strip())
        if not status:
            status = "CLOSED_WITH_RESIDUALS" if res else "OPEN"
        return TerminalReceipt(
            run_id=run_id,
            status=status,
            residual_open_ids=res,
            notes=tuple(notes)
            + ("StaticTerminalizer: diagnostic only", "promotes=False"),
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticTerminalizer",
            status="STUB_READY",
            residual_open_ids=(),
            notes=("Terminal receipt only; not promotion",),
        )
