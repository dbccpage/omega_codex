"""Fail closed when git diff or a Gate 5 measurement cannot be read."""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.cicd import (
    GateStatus,
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
    active_gate_specs,
)
from anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context import (
    CiExecutionContext,
    ExecutionContextConfig,
)
from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
    ensure_gate_catalog,
)
from anomalon.omega_engine.operations.use_cases.cicd import code_scoring_evaluator as scoring

_BASE = "a" * 40
_HEAD = "b" * 40


class _Completed:
    def __init__(self, returncode: int, stdout: str = "", stderr: str = "") -> None:
        self.returncode = returncode
        self.stdout = stdout
        self.stderr = stderr


def _context(root: Path) -> CiExecutionContext:
    return CiExecutionContext(ExecutionContextConfig(repo_root=root))


@pytest.mark.parametrize("failure", ["missing", "nonzero"])
def test_failed_git_diff_refuses_and_does_not_pass_rustfmt(monkeypatch, tmp_path, failure):
    def fake_run(argv, **_kwargs):
        command = list(argv)
        if len(command) >= 2 and command[0] == "git" and command[1] == "diff":
            if failure == "missing":
                raise FileNotFoundError("git")
            return _Completed(1, "", "fatal: bad revision")
        raise AssertionError(f"unexpected command {command}")

    monkeypatch.setattr(
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context.subprocess.run",
        fake_run,
    )
    ctx = _context(tmp_path)
    with pytest.raises(LocalCiReceiptError) as missing_manifest:
        ctx.build_candidate_manifest(_BASE, _HEAD)
    assert missing_manifest.value.code == LocalCiReceiptErrorCode.IO_ERROR
    assert "git diff" in missing_manifest.value.message

    with pytest.raises(LocalCiReceiptError) as refused:
        ctx.run_all_active_gates(base_oid=_BASE, head_oid=_HEAD)
    assert refused.value.code == LocalCiReceiptErrorCode.IO_ERROR
    assert refused.value.code != GateStatus.PASS


def test_get_git_oid_refuses_a_failed_rev_parse(monkeypatch, tmp_path):
    def fake_run(argv, **_kwargs):
        command = list(argv)
        if command[:2] == ["git", "rev-parse"]:
            raise FileNotFoundError("git")
        raise AssertionError(f"unexpected command {command}")

    monkeypatch.setattr(
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context.subprocess.run",
        fake_run,
    )
    with pytest.raises(LocalCiReceiptError) as refused:
        _context(tmp_path).get_git_oid("HEAD")
    assert refused.value.code == LocalCiReceiptErrorCode.IO_ERROR
    assert "0" * 40 not in refused.value.message


def test_get_git_oid_refuses_forty_zeros(monkeypatch, tmp_path):
    def fake_run(argv, **_kwargs):
        return _Completed(0, "0" * 40 + "\n", "")

    monkeypatch.setattr(
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context.subprocess.run",
        fake_run,
    )
    with pytest.raises(LocalCiReceiptError) as refused:
        _context(tmp_path).get_git_oid("HEAD")
    assert refused.value.code == LocalCiReceiptErrorCode.IO_ERROR
    assert "invalid OID" in refused.value.message


def test_get_git_oid_returns_a_rev_parse_oid(monkeypatch, tmp_path):
    oid = "a" * 40

    def fake_run(argv, **_kwargs):
        return _Completed(0, oid + "\n", "")

    monkeypatch.setattr(
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context.subprocess.run",
        fake_run,
    )
    assert _context(tmp_path).get_git_oid("HEAD") == oid


def test_successful_empty_diff_may_pass_rustfmt_without_a_process(monkeypatch, tmp_path):
    calls: list[list[str]] = []

    def fake_run(argv, **_kwargs):
        command = list(argv)
        calls.append(command)
        if len(command) >= 2 and command[0] == "git" and command[1] == "diff":
            return _Completed(0, "", "")
        raise AssertionError(f"process started: {command}")

    monkeypatch.setattr(
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context.subprocess.run",
        fake_run,
    )
    ensure_gate_catalog()
    ctx = _context(tmp_path)
    manifest = ctx.build_candidate_manifest(_BASE, _HEAD)
    assert manifest.entries == ()
    gate = next(gate for gate in active_gate_specs() if gate.gate_id == "rustfmt_changed_candidate_v1")
    result = ctx.execute_gate_spec(gate, manifest)
    assert result.status is GateStatus.PASS
    assert result.exit_code == 0
    assert all(command[0] != "rustfmt" for command in calls)


def test_lizard_exception_is_a_measurement_refusal(tmp_path, monkeypatch):
    source = tmp_path / "measured.py"
    source.write_text("def measured():\n    return 1\n", encoding="utf-8")

    class _Lizard:
        @staticmethod
        def analyze_file(_path: str):
            raise RuntimeError("lizard exploded\nsecond line")

    monkeypatch.setattr(scoring, "_HAS_LIZARD", True)
    monkeypatch.setattr(scoring, "lizard", _Lizard, raising=False)
    score = scoring.evaluate_gate5_structure_and_complexity(
        source, source.read_text(encoding="utf-8"), "Python"
    )
    assert score.grade is None
    assert score.grade != "A"
    assert "measurement refusal" in score.rationale
    assert "\n" not in score.rationale

    receipt = scoring.evaluate_scoring_rubric(
        [source],
        enforced=True,
        min_required_grade="A",
        validate_schema=True,
    )
    assert receipt.schema_validation_passed, receipt.validation_errors
    assert receipt.status == "FAIL"
    assert receipt.records[0]["gates"]["G5"] is None
    assert receipt.records[0]["complexity"]["grade"] != "A"


def test_measured_ccn_ten_is_still_grade_a(tmp_path, monkeypatch):
    source = tmp_path / "measured.py"
    source.write_text("def measured():\n    return 1\n", encoding="utf-8")

    class _Func:
        cyclomatic_complexity = 10
        name = "measured"

    class _Analysis:
        function_list = [_Func()]
        nloc = 2

    class _Lizard:
        @staticmethod
        def analyze_file(_path: str):
            return _Analysis()

    monkeypatch.setattr(scoring, "_HAS_LIZARD", True)
    monkeypatch.setattr(scoring, "lizard", _Lizard, raising=False)
    score = scoring.evaluate_gate5_structure_and_complexity(
        source, source.read_text(encoding="utf-8"), "Python"
    )
    assert score.grade == "A"


def test_unimported_lizard_does_not_grade_python_gate5_a(tmp_path, monkeypatch):
    source = tmp_path / "measured.py"
    source.write_text("def measured():\n    return 1\n", encoding="utf-8")
    text = source.read_text(encoding="utf-8")

    monkeypatch.setattr(scoring, "_HAS_LIZARD", False)
    score = scoring.evaluate_gate5_structure_and_complexity(source, text, "Python")
    assert score.grade is None
    assert score.grade != "A"
    assert "measurement refusal" in score.rationale
    assert "standard linear control flow" not in score.rationale

    receipt = scoring.evaluate_scoring_rubric(
        [source],
        enforced=True,
        min_required_grade="A",
        validate_schema=True,
    )
    assert receipt.schema_validation_passed, receipt.validation_errors
    assert receipt.status == "FAIL"
    assert receipt.authority_effect == "None"
    assert receipt.records[0]["gates"]["G5"] is None
    assert receipt.records[0]["complexity"]["grade"] != "A"

    class _Func:
        cyclomatic_complexity = 10
        name = "measured"

    class _Analysis:
        function_list = [_Func()]
        nloc = 2

    class _Lizard:
        @staticmethod
        def analyze_file(_path: str):
            return _Analysis()

    monkeypatch.setattr(scoring, "_HAS_LIZARD", True)
    monkeypatch.setattr(scoring, "lizard", _Lizard, raising=False)
    measured = scoring.evaluate_gate5_structure_and_complexity(source, text, "Python")
    assert measured.grade == "A"

    class _Boom:
        @staticmethod
        def analyze_file(_path: str):
            raise RuntimeError("lizard exploded\nsecond line")

    monkeypatch.setattr(scoring, "lizard", _Boom, raising=False)
    refused = scoring.evaluate_gate5_structure_and_complexity(source, text, "Python")
    assert refused.grade is None
    assert refused.grade != "A"
    assert "measurement refusal" in refused.rationale
    assert "\n" not in refused.rationale


def _ls_tree_failing_run(command_log):
    def fake_run(argv, **_kwargs):
        command = list(argv)
        command_log.append(command)
        if command[:2] == ["git", "diff"]:
            return _Completed(0, "changed.py\n", "")
        if command[:2] == ["git", "ls-tree"]:
            return _Completed(128, "", "fatal: not a git repository")
        raise AssertionError(f"unexpected command {command}")

    return fake_run


def test_failed_ls_tree_refuses_manifest_and_never_yields_zero_blob(monkeypatch, tmp_path):
    (tmp_path / "changed.py").write_text("x = 1\n", encoding="utf-8")
    monkeypatch.setattr(
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context.subprocess.run",
        _ls_tree_failing_run([]),
    )
    with pytest.raises(LocalCiReceiptError) as refused:
        _context(tmp_path).build_candidate_manifest(_BASE, _HEAD)
    assert refused.value.code == LocalCiReceiptErrorCode.IO_ERROR
    assert "git ls-tree" in refused.value.message


def test_failed_ls_tree_refuses_evaluator_anchors(monkeypatch):
    monkeypatch.setattr(
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context.subprocess.run",
        _ls_tree_failing_run([]),
    )
    ctx = CiExecutionContext()
    with pytest.raises(LocalCiReceiptError) as refused:
        ctx.get_evaluator_anchors()
    assert refused.value.code == LocalCiReceiptErrorCode.IO_ERROR


def test_missing_anchor_file_refuses_and_is_not_zero_filled(tmp_path):
    with pytest.raises(LocalCiReceiptError) as refused:
        _context(tmp_path).get_evaluator_anchors()
    assert refused.value.code == LocalCiReceiptErrorCode.IO_ERROR
    assert "missing" in refused.value.message
