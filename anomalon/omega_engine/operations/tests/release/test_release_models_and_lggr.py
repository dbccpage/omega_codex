# -*- coding: utf-8 -*-
"""Tests for release models, LGGR I gluing arithmetic, and surface map loader.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/release/)
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.release.errors import ReleaseMeasurementError
from anomalon.omega_engine.operations.domain.release.lggr import classify_gluing
from anomalon.omega_engine.operations.domain.release.models import (
    DeferredLists,
    GateResult,
    GateStatus,
    LggrAuditReport,
    RcGateReceipt,
    SurfaceReport,
    ToolchainInfo,
)
from anomalon.omega_engine.operations.use_cases.release.rc_gate_receipt import (
    load_surfaces_map,
    verify_rc_receipt,
    write_rc_receipt,
)


def _make_dummy_receipt(authority_effect: str = "None") -> RcGateReceipt:
    gate_pass = GateResult("G1", GateStatus.PASS, "detail")
    surface = SurfaceReport(
        surface_key="DEMO",
        name="DEMO",
        root_path="pkg",
        is_policy_surface=True,
        g1_owning_doc=gate_pass,
        g2_fixture=gate_pass,
        g3_trace_harness=gate_pass,
        g4_runbook=gate_pass,
        g5_no_blind_gates=gate_pass,
    )
    return RcGateReceipt(
        schema_version="omega.rc_gate_receipt.v1",
        operator_acceptance="OPERATOR_RECORD_ABSENT",
        rc_ready=True,
        target_version="1.0.0-rc.1",
        head_commit="0123456789",
        commit_timestamp="2026-09-29T11:00:00Z",
        toolchain=ToolchainInfo(python_version="3.12.10"),
        policy_surfaces={"DEMO": surface},
        informational_surfaces={},
        lggr_audit=LggrAuditReport(
            d1_failure_modes_covered=True,
            lggr1_evaluator_defect={"has_local_green_global_red": False},
            lggr5_soundness={"status": "PASS"},
            audit_passed=True,
        ),
        deferred=DeferredLists(),
        blockers=[],
        authority_effect=authority_effect,
    )


@pytest.mark.parametrize(
    ("e1", "e2", "eg", "expected_delta", "expected_class", "expected_local_green_global_red"),
    [
        (True, True, True, 0, "ZeroDefect", False),
        (True, True, False, -1, "NegativeGluingDefect", True),
        (True, False, True, 1, "PositiveGluingDefect", False),
        (True, False, False, 0, "ZeroDefect", False),
        (False, True, True, 1, "PositiveGluingDefect", False),
        (False, True, False, 0, "ZeroDefect", False),
        (False, False, True, 1, "PositiveGluingDefect", False),
        (False, False, False, 0, "ZeroDefect", False),
    ],
)
def test_classify_gluing_exhaustive_truth_table(
    e1: bool,
    e2: bool,
    eg: bool,
    expected_delta: int,
    expected_class: str,
    expected_local_green_global_red: bool,
) -> None:
    """classify_gluing calculates exact ΔE = eg - (e1 ∧ e2) across all 8 truth-table states."""
    result = classify_gluing(e1, e2, eg)
    assert result["e1"] is e1
    assert result["e2"] is e2
    assert result["eg"] is eg
    assert result["local_product"] is (e1 and e2)
    assert result["delta_eval"] == expected_delta
    assert result["defect_class"] == expected_class
    assert result["has_local_green_global_red"] is expected_local_green_global_red


@pytest.mark.parametrize(
    "invalid_input",
    [
        (1, True, True),
        (True, 0, True),
        (True, True, "True"),
        (None, True, True),
    ],
)
def test_classify_gluing_rejects_non_bool_types(invalid_input: tuple[object, object, object]) -> None:
    """classify_gluing strictly requires boolean types, rejecting ints and objects."""
    e1, e2, eg = invalid_input
    with pytest.raises(TypeError, match="lggr comparisons require bool, not int"):
        classify_gluing(e1, e2, eg)  # type: ignore[arg-type]


def test_rc_gate_receipt_enforces_none_authority_effect() -> None:
    """RcGateReceipt raises ValueError if authority_effect is not 'None'."""
    with pytest.raises(ValueError, match="authority_effect must be 'None'"):
        _make_dummy_receipt(authority_effect="Universal")


def test_load_surfaces_map_success_and_errors(tmp_path: Path) -> None:
    """load_surfaces_map validates existence and dictionary schema of YAML surface maps."""
    # 1. Missing file
    with pytest.raises(FileNotFoundError, match="Missing release surfaces map"):
        load_surfaces_map(tmp_path / "nonexistent.yaml")

    # 2. Non-dict YAML
    list_yaml = tmp_path / "surfaces_list.yaml"
    list_yaml.write_text("- item1\n- item2\n", encoding="utf-8")
    with pytest.raises(ReleaseMeasurementError, match="Release surface map is not an object"):
        load_surfaces_map(list_yaml)

    # 3. Valid YAML dict
    valid_yaml = tmp_path / "valid_surfaces.yaml"
    valid_yaml.write_text("surfaces:\n  CORE:\n    name: CORE\n", encoding="utf-8")
    loaded = load_surfaces_map(valid_yaml)
    assert "surfaces" in loaded
    assert "CORE" in loaded["surfaces"]


def test_write_and_verify_rc_receipt_roundtrip(tmp_path: Path) -> None:
    """write_rc_receipt writes receipt JSON and sidecar, and verify_rc_receipt confirms parity."""
    receipt = _make_dummy_receipt()
    out_file = tmp_path / "output_receipts" / "rc_gate_receipt.json"

    target, sidecar = write_rc_receipt(receipt, out_file)
    assert target == out_file
    assert target.is_file()
    assert sidecar.is_file()

    loaded = json.loads(target.read_text(encoding="utf-8"))
    assert loaded["schema_version"] == "omega.rc_gate_receipt.v1"
    assert loaded["authority_effect"] == "None"
    assert "DEMO" in loaded["policy_surfaces"]

    # Verification passes
    verify_rc_receipt(target)

    # Tampered receipt causes verification error
    target.write_text(target.read_text(encoding="utf-8") + "\n# tamper\n", encoding="utf-8")
    with pytest.raises(ReleaseMeasurementError, match="Receipt sidecar does not match"):
        verify_rc_receipt(target)
