"""Finite catalog and canonical entry-point census for strict local CI."""

from __future__ import annotations

import hashlib
import inspect
import os
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_governance.infrastructure.cicd_process_flow import review_pr as reviewer
from anomalon.omega_engine.operations.domain import cicd as protocol
from anomalon.omega_engine.operations.infrastructure.cicd import local_ci_host as host
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    resolve_gate_invocation,
)

ROOT = Path(__file__).resolve().parents[5]


def test_local_ci_catalog_runner_paths_exist() -> None:
    for gate in protocol.active_gate_specs():
        route = gate.route
        cwd = ROOT if gate.cwd == "." else ROOT / gate.cwd
        assert cwd.is_dir()
        if isinstance(route, protocol.PythonGateRouteV1):
            assert (ROOT / route.entrypoint).is_file()
        elif isinstance(route, protocol.ToolGateRouteV1):
            assert route.tool_id == "rustfmt"
        else:  # pragma: no cover - active catalog is discriminated
            pytest.fail(f"active gate has inert route: {gate.gate_id}")


def test_local_ci_active_entrypoints_are_canonical() -> None:
    python_routes = tuple(
        gate.route
        for gate in protocol.active_gate_specs()
        if isinstance(gate.route, protocol.PythonGateRouteV1)
    )
    assert all(
        "omega_engine/anomalon/omega_engine/operations" not in route.entrypoint
        for route in python_routes
    )
    assert all("\\" not in route.entrypoint for route in python_routes)
    assert all(route.argv[0] != "py" for route in python_routes)
    manifest = protocol.CanonicalCandidateManifestV1(
        base_oid="1" * 40,
        head_oid="2" * 40,
        entries=(),
    )
    for gate in protocol.active_gate_specs():
        resolved = resolve_gate_invocation(gate, manifest)
        if isinstance(gate.route, protocol.PythonGateRouteV1):
            assert resolved.resolved_argv[:2] == (sys.executable, "-B")


def test_local_ci_package_entrypoint_runs_without_pythonpath_mutation() -> None:
    environment = {
        key: value
        for key, value in os.environ.items()
        if key.upper() not in {"PYTHONHOME", "PYTHONPATH"}
    }
    completed = subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "anomalon.omega_engine.operations.entrypoints.local_ci",
            "--help",
        ],
        cwd=ROOT,
        env=environment,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="strict",
        timeout=30,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
    assert "--expected-head" in completed.stdout
    assert "--expected-main" in completed.stdout
    assert "--nonce" in completed.stdout
    assert "--report-file" in completed.stdout


def test_local_ci_historical_receipts_are_not_runtime_inputs() -> None:
    active_paths = (
        ROOT / "anomalon/omega_engine/operations/use_cases/cicd/evidence/local_ci_report.json",
        ROOT / "anomalon/omega_engine/operations/use_cases/cicd/evidence/local_ci_report.md",
        ROOT / "anomalon/omega_engine/operations/applications/oecicd/evidence/local_ci_report.json",
        ROOT / "anomalon/omega_engine/operations/applications/oecicd/evidence/local_ci_report.md",
        ROOT / "anomalon/omega_engine/operations/cicd/evidence/local_ci_report.json",
        ROOT / "anomalon/omega_engine/operations/cicd/evidence/local_ci_report.md",
        ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/local_ci_report.json",
        ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/local_ci_report.md",
    )
    assert all(not path.exists() and not path.is_symlink() for path in active_paths)

    historical_files = {
        ROOT
        / (
            "anomalon/omega_engine/operations/use_cases/cicd/evidence/historical/"
            "local_ci_report_e891ebc089a65a75376d921e09cbf956d612bc51.json"
        ): (
            5888,
            "a65232af055cbe2cdb65a5da6f03de11712230f79d53bd0fac65122b439ccb55",
        ),
        ROOT
        / (
            "anomalon/omega_engine/operations/use_cases/cicd/evidence/historical/"
            "local_ci_report_e891ebc089a65a75376d921e09cbf956d612bc51.md"
        ): (
            575,
            "5a20c85ed2153f2c20e1f3e542f1f1eddf6f5f26047a2e63d8cebfd979e07f5f",
        ),
        ROOT
        / (
            "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/historical/"
            "local_ci_report_legacy_unbound.json"
        ): (
            782,
            "1245bdfbe694c53d165f11a1662ec868de5d60c8045f73eb21a593c856b47742",
        ),
        ROOT
        / (
            "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/historical/"
            "local_ci_report_legacy_unbound.md"
        ): (
            417,
            "4e643fc607c0d99da35be832dbd4b740ad6947f2a771693d32356909ffc4bd48",
        ),
    }
    for path, (expected_size, expected_sha256) in historical_files.items():
        payload = path.read_bytes().replace(b"\r\n", b"\n")
        assert len(payload) == expected_size
        assert hashlib.sha256(payload).hexdigest() == expected_sha256

    runtime_sources = (
        inspect.getsource(host),
        inspect.getsource(protocol),
        inspect.getsource(reviewer),
    )
    assert all(
        "evidence/historical/local_ci_report" not in source
        for source in runtime_sources
    )
    assert all("LOCAL_CI_REPORT_PATH" not in source for source in runtime_sources)
    assert "--report-file" in runtime_sources[0]

    server_path = ROOT / "server.ts"
    if server_path.is_file():
        server_source = server_path.read_text(encoding="utf-8")
        assert "evidence/historical/local_ci_report" not in server_source
        assert (
            '"anomalon/omega_engine/operations/use_cases/cicd/evidence/local_ci_report.json"'
            in server_source
        )
        assert '"anomalon/omega_engine/operations/receipts/historical_evidence_20261011/local_ci_report.json"' in server_source
        assert "return res.status(404).json" in server_source


def test_contract_import_boundary_gate_is_present_and_required() -> None:
    gate = next(
        item
        for item in protocol.GATE_CATALOG_V3
        if item.gate_id == "contracts_import_boundary_v1"
    )
    assert gate.disposition is protocol.GateDisposition.REQUIRED
    assert gate.route.runner_kind == "PYTHON"
    assert (ROOT / gate.route.entrypoint).is_file()
    assert gate.route.argv[1] == "omega_engine_governance.frontend.cli.import_boundary_cli"


def test_catalog_has_exactly_fifteen_required_four_advisory_and_eighteen_quarantined() -> (
    None
):
    dispositions = tuple(gate.disposition for gate in protocol.GATE_CATALOG_V3)
    assert dispositions.count(protocol.GateDisposition.REQUIRED) == 15
    assert dispositions.count(protocol.GateDisposition.ADVISORY) == 4
    assert dispositions.count(protocol.GateDisposition.QUARANTINED) == 18


def test_inherited_rust_v1_contract_rail_is_quarantined_stale_topology() -> None:
    gate = next(
        item
        for item in protocol.GATE_CATALOG_V3
        if item.gate_id == "rust_v1_contract_corpus_legacy_v1"
    )
    assert gate.disposition is protocol.GateDisposition.QUARANTINED
    assert isinstance(gate.route, protocol.QuarantinedGateRouteV1)
    assert gate.route.residual_code == "STALE_TOPOLOGY"
    assert gate.timeout_seconds == 0


def test_quarantined_routes_have_zero_timeout_and_never_spawn(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    manifest = protocol.CanonicalCandidateManifestV1(
        base_oid="1" * 40,
        head_oid="2" * 40,
        entries=(),
    )
    for gate in protocol.quarantined_gate_specs():
        assert gate.timeout_seconds == 0
        assert isinstance(gate.route, protocol.QuarantinedGateRouteV1)
        with pytest.raises(protocol.LocalCiReceiptError) as caught:
            resolve_gate_invocation(gate, manifest)
        assert caught.value.code is protocol.LocalCiReceiptErrorCode.QUARANTINED_ROUTE
