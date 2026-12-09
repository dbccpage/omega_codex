"""Unit and architectural fitness tests for oecicd MVC layers."""

from __future__ import annotations

import json
import subprocess
from unittest.mock import MagicMock

from anomalon.omega_engine.operations.controllers.cicd_controller import (
    LocalCiController,
)
from anomalon.omega_engine.operations.domain.cicd import (
    GateStatus,
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
    active_gate_specs,
)
from anomalon.omega_engine.operations.frontend.cli.local_ci_cli import CliView
from anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context import (
    CiExecutionContext,
)


def test_oecicd_controller_status() -> None:
    controller = LocalCiController()
    response = controller.api_get_status({})
    assert response["status"] == "HEALTHY"
    assert response["app_id"] == "anomalon.omega_engine.operations.use_cases.cicd"
    assert len(response["catalog_digest"]) == 64


def test_oecicd_controller_catalog_inspection() -> None:
    controller = LocalCiController()
    response = controller.api_inspect_catalog({})
    assert response["status"] == "SUCCESS"
    assert response["active_gates_count"] > 0
    assert response["quarantined_gates_count"] > 0
    assert len(response["active_gates"]) == response["active_gates_count"]
    assert len(response["quarantined_gates"]) == response["quarantined_gates_count"]


def test_oecicd_cli_view_rendering() -> None:
    # Test JSON rendering
    payload = {"status": "HEALTHY", "test": True}
    rendered_json = CliView.render_json(payload)
    assert json.loads(rendered_json) == payload

    # Test Catalog rendering
    controller = LocalCiController()
    catalog_resp = controller.api_inspect_catalog({})
    rendered_catalog = CliView.render_catalog(catalog_resp, json_mode=False)
    assert "OECICD GATE CATALOG V3" in rendered_catalog
    assert "ACTIVE GATES:" in rendered_catalog


def test_oecicd_execution_context_defaults() -> None:
    ctx = CiExecutionContext()
    assert ctx.repo_root.exists()
    assert len(ctx.get_git_oid("HEAD")) == 40


def test_evaluator_anchors_are_sorted_by_utf8_name() -> None:
    """LocalCiInvocationV1 refuses unsorted anchors. Hand order was protocol_core then host_adapter; UTF-8 order is the reverse."""
    ctx = CiExecutionContext()
    names = [anchor.name for anchor in ctx.get_evaluator_anchors()]
    assert names, "no evaluator anchors; the sort below is vacuous"
    assert names == sorted(names, key=lambda name: name.encode("utf-8"))
    assert names.index("host_adapter") < names.index("protocol_core")


def test_gate_start_failure_with_newlines_still_yields_a_result(monkeypatch) -> None:
    """GateResult.detail forbids control characters. A raw exception string used to raise from the failure path."""
    ctx = CiExecutionContext()
    gates = active_gate_specs()
    assert gates, "no active gates; the failure path below is vacuous"
    head = ctx.get_git_oid("HEAD")
    base = ctx.get_git_oid("HEAD~1")
    manifest = ctx.build_candidate_manifest(base, head)

    def boom(*_args, **_kwargs):
        raise OSError("cannot exec\npython\nbinary")

    monkeypatch.setattr(subprocess, "run", boom)
    gate_to_test = next(g for g in gates if g.runner_kind == "PYTHON")
    result = ctx.execute_gate_spec(gate_to_test, manifest)
    assert result.status is GateStatus.UNAVAILABLE
    assert "\n" not in result.detail
    assert "cannot exec" in result.detail


def test_oecicd_controller_error_handling() -> None:
    mock_ctx = MagicMock()
    mock_ctx.run_all_active_gates.side_effect = LocalCiReceiptError(
        LocalCiReceiptErrorCode.REQUIRED_GATE_NONPASS,
        "Required gate failed",
    )
    controller = LocalCiController(execution_context=mock_ctx)
    resp = controller.api_evaluate_gates({})
    assert resp["status"] == "REFUSED"
    assert resp["error"]["code"] == "REQUIRED_GATE_NONPASS"


def test_local_ci_cli_parser_pre_clean_teamwork_flag() -> None:
    from anomalon.omega_engine.operations.frontend.cli.local_ci_cli import build_parser

    parser = build_parser()
    args = parser.parse_args(["--pre-clean-teamwork"])
    assert args.pre_clean_teamwork is True

    args_default = parser.parse_args([])
    assert args_default.pre_clean_teamwork is False


def test_cicd_controller_pre_clean_teamwork_invocation(monkeypatch) -> None:
    import pytest

    from anomalon.omega_engine.operations.controllers.cicd_controller import (
        CicdController,
    )

    called_args = []

    def mock_run_harvest(argv):
        called_args.append(argv)
        return 0

    monkeypatch.setattr(
        "anomalon.omega_engine.operads.frontend.cli.harvest_cli.run_harvest_cli",
        mock_run_harvest,
    )

    mock_ctx = MagicMock()
    mock_receipt = MagicMock()
    mock_ctx.run_all_active_gates.return_value = (mock_receipt, ())

    controller = CicdController(execution_context=mock_ctx)
    receipt, results = controller.run_local_ci(pre_clean_teamwork=True)

    assert called_args == [["pre-clean-teamwork", "--clear-after"]]
    assert receipt == mock_receipt

    # Now verify refusal when pre-clean returns non-zero
    def mock_run_harvest_fail(argv):
        return 1

    monkeypatch.setattr(
        "anomalon.omega_engine.operads.frontend.cli.harvest_cli.run_harvest_cli",
        mock_run_harvest_fail,
    )

    with pytest.raises(RuntimeError) as exc_info:
        controller.run_local_ci(pre_clean_teamwork=True)
    assert "PRE_CLEAN_HARVEST_GATE_FAILED" in str(exc_info.value)

