"""
--- yaml
title: omega_factory_interfaces_pipeline
file_name: pipeline.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
invariance_level: Tier 3
logic_system: EPIC-ORT-OEARS-SCALE-004 / S1 pipeline interface
substrate: Python
---

Pipeline factory interface: ordered stage graph over a frozen carrier.

AuthorityEffect: None. Does not execute skill panels or mint authority.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, List, Mapping, Protocol, Sequence, runtime_checkable

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    S1_RESIDUAL_OPEN_IDS,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
    merge_residual_ids,
)

INTERFACE_ID = "pipeline"


@dataclass(frozen=True)
class PipelineStage:
    """One ordered stage node in a factory pipeline graph."""

    stage_id: str
    order: int
    title: str = ""
    skill_id: str = ""
    description: str = ""

    def __post_init__(self) -> None:
        if not self.stage_id.strip():
            raise FactoryInterfaceError("stage_id required")
        if self.order < 0:
            raise FactoryInterfaceError("order must be >= 0")

    def to_dict(self) -> dict[str, Any]:
        return {
            "stage_id": self.stage_id,
            "order": self.order,
            "title": self.title,
            "skill_id": self.skill_id,
            "description": self.description,
        }


@dataclass(frozen=True)
class PipelinePlan:
    """Read-only ordered plan; never applies package diffs."""

    stages: tuple[PipelineStage, ...]
    carrier_id: str = ""
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    notes: tuple[str, ...] = field(default_factory=tuple)

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect,
            claims_global_green=self.claims_global_green,
        )
        orders = [s.order for s in self.stages]
        if orders != sorted(orders):
            raise FactoryInterfaceError(
                "pipeline stages must be ordered by order field"
            )
        ids = [s.stage_id for s in self.stages]
        if len(ids) != len(set(ids)):
            raise FactoryInterfaceError("duplicate stage_id in pipeline")

    @property
    def stage_ids(self) -> List[str]:
        return [s.stage_id for s in self.stages]

    def to_dict(self) -> dict[str, Any]:
        return {
            "carrier_id": self.carrier_id,
            "stages": [s.to_dict() for s in self.stages],
            "stage_ids": self.stage_ids,
            "residual_open_ids": list(self.residual_open_ids),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
        }


@runtime_checkable
class FactoryPipeline(Protocol):
    """Protocol for ordered stage-graph planning (no authority mint)."""

    def plan(self, carrier_id: str = "") -> PipelinePlan:
        """Return a read-only ordered stage plan."""
        ...

    def describe(self) -> InterfaceReceipt:
        """Emit a diagnostic receipt for this surface."""
        ...


class StaticPipeline:
    """In-memory pipeline stub: freezes a provided stage sequence."""

    def __init__(
        self,
        stages: Sequence[PipelineStage],
        *,
        extra_residuals: Sequence[str] = (),
        notes: Sequence[str] = (),
    ) -> None:
        self._stages = tuple(stages)
        self._extra_residuals = tuple(extra_residuals)
        self._notes = tuple(notes)
        # Validate shape early.
        _ = PipelinePlan(stages=self._stages)

    def plan(self, carrier_id: str = "") -> PipelinePlan:
        residuals = merge_residual_ids(S1_RESIDUAL_OPEN_IDS, self._extra_residuals)
        return PipelinePlan(
            stages=self._stages,
            carrier_id=carrier_id,
            residual_open_ids=residuals,
            notes=self._notes
            + (
                "StaticPipeline is PROTO-only; does not run skill panels",
                "No auto-apply of package diffs",
            ),
        )

    def describe(self) -> InterfaceReceipt:
        plan = self.plan()
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="StaticPipeline",
            status="STUB_READY",
            residual_open_ids=plan.residual_open_ids,
            notes=plan.notes,
            payload=plan.to_dict(),
        )


def ordered_stages_from_dicts(
    rows: Sequence[Mapping[str, Any]],
) -> tuple[PipelineStage, ...]:
    """Build ordered PipelineStage tuple from dict-like catalog rows."""
    stages: List[PipelineStage] = []
    for i, row in enumerate(rows):
        stage_id = str(row.get("stage_id") or row.get("id") or "").strip()
        if not stage_id:
            raise FactoryInterfaceError(f"row {i}: stage_id required")
        order_raw = row.get("order", i)
        try:
            order = int(order_raw)
        except (TypeError, ValueError) as exc:
            raise FactoryInterfaceError(f"row {i}: bad order {order_raw!r}") from exc
        stages.append(
            PipelineStage(
                stage_id=stage_id,
                order=order,
                title=str(row.get("title") or ""),
                skill_id=str(row.get("skill_id") or ""),
                description=str(row.get("description") or ""),
            )
        )
    stages_sorted = tuple(sorted(stages, key=lambda s: s.order))
    return stages_sorted
