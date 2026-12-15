"""
--- yaml
title: oears_pipeline_adapter
file_name: oears_pipeline.py
file_location: omega_engine_py/omega_factory_interfaces/adapters
status: Goo
invariance_level: Tier 3
logic_system: EPIC-ORT-OEARS-SCALE-004 / S1 pipeline adapter over oears_host
substrate: Python
---

Bind FactoryPipeline to oears_host stage catalog (RIP_PAPERS_STAGE_PIPELINE).

Read-only plan. Does not execute StageDriver or skill panels.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Optional, Sequence

from omega_factory_interfaces.pipeline import (
    INTERFACE_ID,
    FactoryPipeline,
    PipelinePlan,
    StaticPipeline,
    ordered_stages_from_dicts,
)
from omega_factory_interfaces.types import (
    InterfaceReceipt,
)


def _load_host_catalog() -> list[dict[str, Any]]:
    """Import host catalog only when adapter is used (lazy, optional for unit stubs)."""
    from oears_host.stage_driver import catalog

    return catalog()


class OearsPipelineAdapter:
    """FactoryPipeline over oears_host.stage_driver.RIP_PAPERS_STAGE_PIPELINE.

    Does not rewrite host. Does not run panels. Plan-only.
    """

    def __init__(
        self,
        *,
        catalog_rows: Optional[Sequence[dict[str, Any]]] = None,
        notes: Sequence[str] = (),
    ) -> None:
        rows = list(catalog_rows) if catalog_rows is not None else _load_host_catalog()
        stages = ordered_stages_from_dicts(rows)
        self._inner = StaticPipeline(
            stages,
            extra_residuals=("OEARS-SCALE-004-PIPELINE-HOST-BIND-PLAN-ONLY",),
            notes=tuple(notes)
            + (
                "Bound to oears_host stage catalog",
                "Plan-only; StageDriver execution not invoked",
            ),
        )

    def plan(self, carrier_id: str = "") -> PipelinePlan:
        return self._inner.plan(carrier_id=carrier_id)

    def describe(self) -> InterfaceReceipt:
        plan = self.plan()
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface="OearsPipelineAdapter",
            status="STUB_READY",
            residual_open_ids=plan.residual_open_ids,
            notes=plan.notes,
            payload={
                **plan.to_dict(),
                "bind": "oears_host.stage_driver.catalog",
            },
        )


def default_oears_pipeline() -> FactoryPipeline:
    """Convenience constructor for the host-bound pipeline adapter."""
    return OearsPipelineAdapter()
