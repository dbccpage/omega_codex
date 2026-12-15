"""SCALE-004 S1 — pipeline factory interface + oears host adapter.

Invariants:
- authority_effect == "None"
- claims_global_green is False
- stages ordered; duplicate stage_id refused
- host adapter binds catalog without executing StageDriver
"""

from __future__ import annotations

import pytest

from omega_factory_interfaces.adapters.oears_pipeline import OearsPipelineAdapter
from omega_factory_interfaces.pipeline import (
    PipelinePlan,
    PipelineStage,
    StaticPipeline,
    ordered_stages_from_dicts,
)
from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    S1_RESIDUAL_OPEN_IDS,
)


def test_static_pipeline_plan_authority_none_and_residuals() -> None:
    stages = (
        PipelineStage(stage_id="s0", order=0, title="freeze"),
        PipelineStage(stage_id="s1", order=1, title="improve"),
    )
    pipe = StaticPipeline(stages)
    plan = pipe.plan(carrier_id="carrier-x")
    assert plan.authority_effect == AUTHORITY_EFFECT
    assert plan.claims_global_green is False
    assert plan.stage_ids == ["s0", "s1"]
    assert plan.carrier_id == "carrier-x"
    for rid in S1_RESIDUAL_OPEN_IDS:
        assert rid in plan.residual_open_ids
    receipt = pipe.describe()
    assert receipt.interface_id == "pipeline"
    assert receipt.authority_effect == AUTHORITY_EFFECT
    assert receipt.claims_global_green is False


def test_pipeline_plan_rejects_unordered_stages() -> None:
    with pytest.raises(FactoryInterfaceError, match="ordered"):
        PipelinePlan(
            stages=(
                PipelineStage(stage_id="b", order=2),
                PipelineStage(stage_id="a", order=0),
            )
        )


def test_pipeline_plan_rejects_duplicate_stage_id() -> None:
    with pytest.raises(FactoryInterfaceError, match="duplicate"):
        PipelinePlan(
            stages=(
                PipelineStage(stage_id="dup", order=0),
                PipelineStage(stage_id="dup", order=1),
            )
        )


def test_pipeline_stage_rejects_empty_id() -> None:
    with pytest.raises(FactoryInterfaceError, match="stage_id"):
        PipelineStage(stage_id="  ", order=0)


def test_ordered_stages_from_dicts_sorts_by_order() -> None:
    rows = [
        {"stage_id": "later", "order": 5, "title": "L"},
        {"stage_id": "first", "order": 1, "title": "F"},
    ]
    stages = ordered_stages_from_dicts(rows)
    assert [s.stage_id for s in stages] == ["first", "later"]


def test_oears_pipeline_adapter_binds_host_catalog() -> None:
    adapter = OearsPipelineAdapter()
    plan = adapter.plan(carrier_id="job-demo")
    assert plan.authority_effect == AUTHORITY_EFFECT
    assert plan.claims_global_green is False
    assert len(plan.stages) >= 3  # host rip-papers core has multiple stages
    assert "stage_0_redteam" in plan.stage_ids or plan.stages[0].order == 0
    # Stages strictly non-decreasing order
    orders = [s.order for s in plan.stages]
    assert orders == sorted(orders)
    desc = adapter.describe()
    assert desc.surface == "OearsPipelineAdapter"
    assert desc.payload.get("bind") == "oears_host.stage_driver.catalog"


def test_oears_pipeline_adapter_fixture_catalog_no_host_required() -> None:
    rows = [
        {
            "stage_id": "stage_0_redteam",
            "order": 0,
            "skill_id": "paper-redteam-dialogue",
            "title": "Freeze",
        },
        {
            "stage_id": "stage_1_improver",
            "order": 1,
            "skill_id": "paper-improver",
            "title": "Improve",
        },
    ]
    adapter = OearsPipelineAdapter(catalog_rows=rows)
    plan = adapter.plan()
    assert plan.stage_ids == ["stage_0_redteam", "stage_1_improver"]
