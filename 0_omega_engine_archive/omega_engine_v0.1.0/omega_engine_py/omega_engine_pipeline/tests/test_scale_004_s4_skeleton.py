"""SCALE-004 S4 — Prompt → Diagnosis → Repair skeleton."""

from __future__ import annotations

import pytest

from omega_engine_pipeline.skeleton import (
    RESIDUAL_FULL_HOST_OPEN,
    SKELETON_STAGE_IDS,
    SkeletonPipeline,
    run_skeleton,
)
from omega_factory_interfaces.types import AUTHORITY_EFFECT, FactoryInterfaceError

_H = "c" * 64


def test_skeleton_stage_ids() -> None:
    assert SKELETON_STAGE_IDS == (
        "prompt_ingestion",
        "diagnosis",
        "repair",
    )


def test_skeleton_plan() -> None:
    plan = SkeletonPipeline().plan("carrier-1")
    assert plan["authority_effect"] == AUTHORITY_EFFECT
    assert plan["claims_global_green"] is False
    assert plan["stage_ids"] == list(SKELETON_STAGE_IDS)


def test_skeleton_run_no_apply() -> None:
    receipt = run_skeleton("carrier-x", prompt_digest=_H)
    assert receipt.authority_effect == AUTHORITY_EFFECT
    assert receipt.claims_global_green is False
    assert receipt.proposal_applied is False
    assert receipt.stage_ids == SKELETON_STAGE_IDS
    assert len(receipt.stage_results) == 3
    assert receipt.stage_results[2]["applied"] is False
    assert RESIDUAL_FULL_HOST_OPEN in receipt.residual_open_ids
    assert receipt.terminal_status == "CLOSED_WITH_RESIDUALS"


def test_skeleton_refuses_empty_carrier() -> None:
    with pytest.raises(FactoryInterfaceError, match="carrier_id"):
        run_skeleton("  ")


def test_skeleton_receipt_forbids_applied_flag() -> None:
    from omega_engine_pipeline.skeleton import SkeletonRunReceipt

    with pytest.raises(FactoryInterfaceError, match="apply"):
        SkeletonRunReceipt(
            carrier_id="c",
            stage_ids=SKELETON_STAGE_IDS,
            stage_results=(),
            terminal_status="OPEN",
            residual_open_ids=(),
            proposal_applied=True,
        )
