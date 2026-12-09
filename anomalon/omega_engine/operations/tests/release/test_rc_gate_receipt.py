"""Witnesses for release-candidate gate measurement.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.release.errors import ReleaseMeasurementError
from anomalon.omega_engine.operations.domain.release.lggr import classify_gluing
from anomalon.omega_engine.operations.domain.release.models import (
    DeferredLists,
    GateStatus,
    LggrAuditReport,
    RcGateReceipt,
    ToolchainInfo,
)
from anomalon.omega_engine.operations.domain.release.ports import MeasurementPorts
from anomalon.omega_engine.operations.domain.release.version import REPO_ROOT
from anomalon.omega_engine.operations.infrastructure.release.adapters import (
    GitWorktreeCheckout,
    host_classify_error,
)
from anomalon.omega_engine.operations.use_cases.release.rc_gate_receipt import (
    generate_rc_receipt,
    measure_g1_owning_doc,
    measure_g2_fixture,
    measure_g3_trace_harness,
    measure_g4_runbook,
    verify_rc_receipt,
    write_rc_receipt,
)

_SURFACES = Path("anomalon/omega_engine/operations") / "domain" / "release" / "release_surfaces.yaml"
_WITNESS = Path("anomalon/omega_engine/operations") / "tests" / "cicd" / "test_gate_fire_witnesses.py"


class RecordingExecutor:
    def __init__(self, g2_code: int = 0, g3_code: int = 0):
        self.g2_code = g2_code
        self.g3_code = g3_code
        self.cwds: list[Path | None] = []
        self.commands: list[list[str]] = []

    def run_command(
        self, cmd: list[str], cwd: Path | None = None, timeout: int | None = None
    ) -> tuple[int, str, str]:
        del timeout
        self.cwds.append(cwd)
        self.commands.append(list(cmd))
        joined = " ".join(cmd)
        if "rc-g2-marker" in joined:
            return self.g2_code, "", "fixture failed"
        if "rc-g3-marker" in joined:
            return self.g3_code, "", "verifier failed"
        return 0, "tool 1.0", ""


class FixedGit:
    def get_head_commit(self) -> str:
        return "0123456789abcdef"

    def get_commit_timestamp(self) -> str:
        return "2026-09-26T00:00:00Z"


class FixedCheckout:
    def __init__(self, root: Path):
        self.root = root
        self.released: Path | None = None

    def materialize(self) -> Path:
        return self.root

    def release(self, path: Path) -> None:
        self.released = path


class RecordingHost:
    def __init__(self, error: str | None = None):
        self.error = error
        self.calls: list[tuple[bool, bool, bool]] = []

    def confirm_classify(self, e1: bool, e2: bool, eg: bool) -> str | None:
        self.calls.append((e1, e2, eg))
        return self.error


def _ports(
    root: Path,
    executor: RecordingExecutor,
    host: RecordingHost | None = None,
) -> tuple[MeasurementPorts, FixedCheckout, RecordingHost]:
    checkout = FixedCheckout(root)
    lggr = host or RecordingHost()
    return (
        MeasurementPorts(executor=executor, git=FixedGit(), checkout=checkout, lggr_host=lggr),
        checkout,
        lggr,
    )


def _green_tree(root: Path) -> None:
    doc = root / "docs" / "owning.md"
    doc.parent.mkdir(parents=True)
    module = root / "pkg" / "mod.py"
    module.parent.mkdir(parents=True)
    module.write_text("value = 1\n", encoding="utf-8")
    (doc.parent / "NOTE.md").write_text("note\n", encoding="utf-8")
    doc.write_text("Module `pkg/mod.py` and note `NOTE.md`.\n", encoding="utf-8")
    (root / "RUNBOOK.md").write_text("echo ok\n", encoding="utf-8")
    witness = root / _WITNESS
    witness.parent.mkdir(parents=True)
    witness.write_text("def test_fire_witness_demo():\n    return None\n", encoding="utf-8")
    surfaces = root / _SURFACES
    surfaces.parent.mkdir(parents=True)
    surfaces.write_text(
        "\n".join(
            [
                "surfaces:",
                "  DEMO:",
                "    name: DEMO",
                "    root_path: pkg",
                "    owning_document: docs/owning.md",
                "    runbook_path: RUNBOOK.md",
                '    fixture_command: "python -c \\"print(\'rc-g2-marker\')\\""',
                '    receipt_verifier: "python -c \\"print(\'rc-g3-marker\')\\""',
                "    fire_witness_ids:",
                "      - demo_v1",
                "    is_policy_surface: true",
                '    notes: ""',
                "informational_surfaces: {}",
                "",
            ]
        ),
        encoding="utf-8",
    )


def test_receipt_rejects_any_authority_effect_other_than_none() -> None:
    with pytest.raises(ValueError, match="authority_effect"):
        RcGateReceipt(
            schema_version="omega.rc_gate_receipt.v1",
            operator_acceptance="NOT_GIVEN",
            rc_ready=False,
            target_version="1.0.0-rc.1",
            head_commit="abc",
            commit_timestamp="2026-09-26T00:00:00Z",
            toolchain=ToolchainInfo(python_version="3"),
            policy_surfaces={},
            informational_surfaces={},
            lggr_audit=LggrAuditReport(
                d1_failure_modes_covered=False,
                lggr1_evaluator_defect={},
                lggr5_soundness={},
                audit_passed=False,
            ),
            deferred=DeferredLists(),
            blockers=[],
            authority_effect="PROMOTED",
        )


def test_classify_gluing_matches_native_classes() -> None:
    negative = classify_gluing(True, True, False)
    assert negative["defect_class"] == "NegativeGluingDefect"
    assert negative["delta_eval"] == -1
    assert negative["has_local_green_global_red"] is True
    assert classify_gluing(False, True, True)["defect_class"] == "PositiveGluingDefect"
    assert classify_gluing(True, True, True)["defect_class"] == "ZeroDefect"


def test_classify_gluing_rejects_int_zero_and_one() -> None:
    with pytest.raises(TypeError):
        classify_gluing(1, True, True)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        classify_gluing(True, 0, False)  # type: ignore[arg-type]


def test_host_outcome_must_unwrap_result() -> None:
    expected = classify_gluing(True, True, True)
    wrapped = {"success": True, "result": {"defect_class": "DefectFree", "delta_eval": 0}}
    assert host_classify_error(wrapped, expected) is not None
    agreed = {"success": True, "result": {"defect_class": "ZeroDefect", "delta_eval": 0}}
    assert host_classify_error(agreed, expected) is None
    assert host_classify_error({"success": True}, expected) == "lggr_classify result missing"


def test_measure_g1_fails_on_missing_owning_doc(tmp_path: Path) -> None:
    result = measure_g1_owning_doc({"owning_document": "nonexistent_doc.md"}, tmp_path)
    assert result.status == GateStatus.FAIL
    assert "not found" in result.detail


def test_measure_g1_accepts_a_path_beside_the_owning_document(tmp_path: Path) -> None:
    doc = tmp_path / "docs" / "owning.md"
    doc.parent.mkdir(parents=True)
    (doc.parent / "NOTE.md").write_text("note\n", encoding="utf-8")
    doc.write_text("See `NOTE.md`.\n", encoding="utf-8")
    result = measure_g1_owning_doc({"owning_document": "docs/owning.md"}, tmp_path)
    assert result.status == GateStatus.PASS


def test_measure_g2_witness_fails_on_exit_1(tmp_path: Path) -> None:
    executor = RecordingExecutor(g2_code=1)
    result = measure_g2_fixture({"fixture_command": "python -c \"print('rc-g2-marker')\""}, executor, tmp_path)
    assert result.status == GateStatus.FAIL
    assert "exit 1" in result.detail


def test_measure_g3_fails_when_verifier_exits_nonzero(tmp_path: Path) -> None:
    executor = RecordingExecutor(g3_code=1)
    result = measure_g3_trace_harness(
        {"receipt_verifier": "python -c \"print('rc-g3-marker')\""},
        executor,
        tmp_path,
    )
    assert result.status == GateStatus.FAIL
    assert "exit 1" in result.detail


def test_measure_g4_missing_runbook_is_not_measured(tmp_path: Path) -> None:
    result = measure_g4_runbook({"runbook_path": None}, RecordingExecutor(), tmp_path)
    assert result.status == GateStatus.NOT_MEASURED
    assert "not measurable" in result.detail


def test_failing_fixture_blocks_rc_and_names_the_surface(tmp_path: Path) -> None:
    """Mutation: if G2 ignores a non-zero exit, this witness goes red."""
    _green_tree(tmp_path)
    executor = RecordingExecutor(g2_code=1)
    ports, checkout, host = _ports(tmp_path, executor)
    receipt = generate_rc_receipt(ports)
    assert checkout.released == tmp_path
    assert receipt.rc_ready is False
    assert [blocker["surface"] for blocker in receipt.blockers] == ["DEMO"]
    assert "G2" in receipt.blockers[0]["failed_gates"]
    comparison = receipt.lggr_audit.lggr1_evaluator_defect["policy_surface_comparisons"][0]
    assert comparison["defect_class"] == "NegativeGluingDefect"
    assert comparison["has_local_green_global_red"] is True
    assert host.calls == [(True, True, False)]
    assert receipt.lggr_audit.audit_passed is False


def test_all_green_fixture_tree_is_rc_ready(tmp_path: Path) -> None:
    _green_tree(tmp_path)
    executor = RecordingExecutor()
    ports, _checkout, host = _ports(tmp_path, executor)
    receipt = generate_rc_receipt(ports)
    assert receipt.authority_effect == "None"
    assert receipt.to_dict()["authority_effect"] == "None"
    assert receipt.rc_ready is True
    assert receipt.blockers == []
    runbook_calls = [
        cmd for cmd in executor.commands
        if "anomalon.omega_engine.operations.use_cases.cicd.runbook_execution" in cmd
    ]
    assert runbook_calls == [[
        sys.executable,
        "-m",
        "anomalon.omega_engine.operations.use_cases.cicd.runbook_execution",
        "--runbook",
        "RUNBOOK.md",
    ]]
    assert receipt.policy_surfaces["DEMO"].g4_runbook.command == (
        "python -m anomalon.omega_engine.operations.use_cases.cicd.runbook_execution --runbook RUNBOOK.md"
    )
    assert receipt.lggr_audit.audit_passed is True
    comparison = receipt.lggr_audit.lggr1_evaluator_defect["policy_surface_comparisons"][0]
    assert comparison["defect_class"] == "ZeroDefect"
    assert host.calls == [(True, True, True)]
    assert tmp_path in executor.cwds


def test_unconfirmed_host_blocks_an_otherwise_green_tree(tmp_path: Path) -> None:
    _green_tree(tmp_path)
    ports, _checkout, _host = _ports(tmp_path, RecordingExecutor(), RecordingHost("lggr host unavailable"))
    receipt = generate_rc_receipt(ports)
    assert receipt.blockers == []
    assert receipt.lggr_audit.audit_passed is False
    assert receipt.rc_ready is False
    assert receipt.lggr_audit.lggr1_evaluator_defect["host_confirmed"] is False


def test_generator_is_byte_reproducible(tmp_path: Path) -> None:
    _green_tree(tmp_path)
    ports, _checkout, _host = _ports(tmp_path, RecordingExecutor())
    receipt = generate_rc_receipt(ports)
    first, first_sidecar = write_rc_receipt(receipt, tmp_path / "run1" / "rc_gate_receipt.json")
    second, second_sidecar = write_rc_receipt(receipt, tmp_path / "run2" / "rc_gate_receipt.json")
    assert first.read_bytes() == second.read_bytes()
    assert first_sidecar.read_text(encoding="utf-8") == second_sidecar.read_text(encoding="utf-8")
    assert first_sidecar.name == "rc_gate_receipt.json.sha256"
    verify_rc_receipt(first)
    first.write_text(first.read_text(encoding="utf-8").replace("DEMO", "FORGED", 1), encoding="utf-8")
    with pytest.raises(ReleaseMeasurementError):
        verify_rc_receipt(first)


def test_soundness_map_does_not_invent_a_linear_pass(tmp_path: Path) -> None:
    _green_tree(tmp_path)
    ports, _checkout, _host = _ports(tmp_path, RecordingExecutor())
    receipt = generate_rc_receipt(ports)
    soundness = receipt.lggr_audit.lggr5_soundness
    assert "linear_gate_incidence_audit" not in soundness
    assert soundness
    assert set(soundness.values()) == {"not linear, not applied"}


def _git(repo: Path, *args: str) -> None:
    proc = subprocess.run(["git", *args], cwd=repo, capture_output=True, text=True, check=False)
    assert proc.returncode == 0, proc.stderr


def test_clean_repository_is_measured_in_place_and_a_dirty_one_is_not(tmp_path: Path) -> None:
    _git(tmp_path, "init")
    _git(tmp_path, "config", "user.email", "release-test@example.com")
    _git(tmp_path, "config", "user.name", "Release Test")
    tracked = tmp_path / "tracked.txt"
    tracked.write_text("committed\n", encoding="utf-8")
    _git(tmp_path, "add", "tracked.txt")
    _git(tmp_path, "commit", "-m", "init")

    checkout = GitWorktreeCheckout(tmp_path)
    clean = checkout.materialize()
    assert clean.resolve() == tmp_path.resolve()
    checkout.release(clean)
    assert tracked.is_file()

    tracked.write_text("dirty\n", encoding="utf-8")
    detached = checkout.materialize()
    try:
        assert detached.resolve() != tmp_path.resolve()
        assert (detached / "tracked.txt").read_text(encoding="utf-8") == "committed\n"
    finally:
        checkout.release(detached)
    assert not detached.exists()
    assert tracked.read_text(encoding="utf-8") == "dirty\n"


def test_committed_receipt_sidecar_matches_bytes() -> None:
    receipt_path = (
        REPO_ROOT
        / "anomalon/omega_engine/operations"
        / "evidence"
        / "release"
        / "oev1.0.0-rc.1"
        / "rc_gate_receipt.json"
    )
    verify_rc_receipt(receipt_path)
    payload = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert payload["authority_effect"] == "None"


def test_current_estate_receipt_identifies_four_policy_blockers() -> None:
    ports, _checkout, host = _ports(REPO_ROOT, RecordingExecutor())
    receipt = generate_rc_receipt(ports)
    assert receipt.rc_ready is False
    assert {blocker["surface"] for blocker in receipt.blockers} == {
        "OEWAS",
        "OEWOLAND",
        "PROVIDERS_OEARS",
        "OEOS",
    }
    oewas = next(blocker for blocker in receipt.blockers if blocker["surface"] == "OEWAS")
    assert "G4" in oewas["failed_gates"]
    assert receipt.policy_surfaces["OEWAS"].g4_runbook.status == GateStatus.NOT_MEASURED
    assert receipt.informational_surfaces["SYMBOL_GAME"].g1_owning_doc.status == GateStatus.PASS
    assert receipt.lggr_audit.d1_failure_modes_covered is True
    assert receipt.lggr_audit.lggr1_evaluator_defect["has_local_green_global_red"] is False
    assert "DefectFree" not in str(receipt.lggr_audit.lggr1_evaluator_defect)
    assert all(call != (True, True, True) for call in host.calls)
