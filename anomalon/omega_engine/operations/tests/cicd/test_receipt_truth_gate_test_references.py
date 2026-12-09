"""Exact root-relative test-reference controls; no executed-file attestation."""

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.controllers import receipt_truth_gate_cli as cli
from anomalon.omega_engine.operations.domain.cicd.truth_gate_models import Finding
from anomalon.omega_engine.operations.domain.rop import Err, Refusal
from anomalon.omega_engine.operations.use_cases.cicd import receipt_truth_gate as legacy
from anomalon.omega_engine.operations.use_cases.cicd import (
    receipt_truth_gate as resolvability_checker,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import (
    ResolvabilityChecker,
)
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate import filesystem_cache


class NoMeasurement:
    def measure(self, _root):
        raise AssertionError("Test-reference checks must not measure Lean/native targets")


def write(root: Path, relative: str, content: str = "# Fixture, never executed.\n") -> Path:
    path = root / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return path


def check(root: Path, reference):
    return ResolvabilityChecker(NoMeasurement()).check(
        root, "packet", {"python": {"test": reference, "result": "PASS"}}
    )


def test_wrong_basename_cannot_discharge_a_missing_exact_path(tmp_path):
    write(tmp_path, "unrelated/test_example.py")
    findings = check(tmp_path, "missing/tests/test_example.py")
    assert [finding.kind for finding in findings] == ["DANGLING_TEST"]


def test_correct_explicit_path_passes_among_same_named_files(tmp_path):
    write(tmp_path, "owned/tests/test_example.py", "# Declared identity.\n")
    write(tmp_path, "unrelated/test_example.py", "# Different identity.\n")
    assert check(tmp_path, "owned/tests/test_example.py") == []


def test_one_component_is_an_exact_root_file_reference(tmp_path):
    write(tmp_path, "test_example.py")
    write(tmp_path, "unrelated/test_example.py")
    assert check(tmp_path, "test_example.py") == []


def test_one_component_does_not_search_nested_same_named_files(tmp_path):
    write(tmp_path, "first/test_example.py")
    write(tmp_path, "second/test_example.py")
    assert [finding.kind for finding in check(tmp_path, "test_example.py")] == ["DANGLING_TEST"]


@pytest.mark.parametrize("reference", (
    "", " ", False, 0, [], {}, "../test_example.py", "./test_example.py",
    "/outside/test_example.py", "//server/share/test_example.py",
    "C:/outside/test_example.py", "C:test_example.py", "owned\\test_example.py",
    "owned/../test_example.py", "owned//test_example.py", "owned/test_example.py/",
    "owned/test_example.py::test_case", "owned/test_example.py:stream",
    "owned/test_example.py\x00", "owned/test_example.py\n", "owned./test_example.py",
    "owned /test_example.py",
))
def test_invalid_reference_spelling_or_type_is_refused(tmp_path, reference):
    assert [finding.kind for finding in check(tmp_path, reference)] == ["INVALID_TEST_REFERENCE"]


def test_absent_or_null_test_citation_preserves_no_reference_behavior(tmp_path):
    checker = ResolvabilityChecker(NoMeasurement())
    assert checker.check(tmp_path, "packet", {"python": {"result": "NOT_ATTEMPTED"}}) == []
    assert check(tmp_path, None) == []


def test_existing_directory_is_not_a_test_file(tmp_path):
    (tmp_path / "owned/test_example.py").mkdir(parents=True)
    assert [finding.kind for finding in check(tmp_path, "owned/test_example.py")] == ["DANGLING_TEST"]


def test_escaping_symlink_is_refused_when_os_permits_creation(tmp_path):
    root = tmp_path / "root"
    root.mkdir()
    outside = write(tmp_path, "outside/test_example.py")
    link = root / "test_example.py"
    try:
        link.symlink_to(outside)
    except OSError as error:
        pytest.skip(f"OS refused owned symlink fixture: {type(error).__name__}")
    assert [finding.kind for finding in check(root, "test_example.py")] == ["INVALID_TEST_REFERENCE"]


def test_explicit_resolution_never_walks_or_uses_legacy_basename_cache(tmp_path, monkeypatch):
    write(tmp_path, "owned/test_example.py")

    def forbidden(*_args, **_kwargs):
        raise AssertionError("Exact reference must not use a discovery walk/cache")

    monkeypatch.setattr(filesystem_cache.os, "walk", forbidden)
    monkeypatch.setattr(filesystem_cache, "test_basenames", forbidden)
    assert check(tmp_path, "owned/test_example.py") == []


def test_legacy_discovery_helper_and_cache_exports_are_unchanged():
    # Do not execute the public whole-tree helper here.
    assert legacy.test_basenames is filesystem_cache.test_basenames
    assert legacy._TEST_NAMES is filesystem_cache._TEST_NAMES


@pytest.mark.parametrize("strict, expected_exit", ((True, 1), (False, 0)))
def test_production_cli_preserves_reference_finding_strictness(tmp_path, monkeypatch, capsys, strict, expected_exit):
    write(tmp_path, "unrelated/test_example.py")
    packet = tmp_path / "packet"
    packet.mkdir()
    write(packet, "execution_receipt.yaml", "python:\n  test: missing/test_example.py\n  result: PASS\n")
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    args = ["--path", str(packet)] + (["--strict"] if strict else [])
    assert cli.main(args) == expected_exit
    assert "DANGLING_TEST" in capsys.readouterr().out


def test_measurement_refusal_short_circuits_later_source_and_python_findings(tmp_path, monkeypatch):
    write(tmp_path, "lean4/lakefile.lean", "lean_lib Declared\n")
    refusal = Refusal(code="CONTROL_REFUSAL", message="Owned failure-routing control", locus="fixture")

    class RefusingMeasurement:
        calls = 0

        def measure(self, _root):
            self.calls += 1
            return Err(refusal)

    measurement = RefusingMeasurement()

    def forbidden_python_check(*_args, **_kwargs):
        raise AssertionError("A measurement refusal must return before Python reference checking")

    monkeypatch.setattr(resolvability_checker, "_test_reference_finding", forbidden_python_check)
    findings = ResolvabilityChecker(measurement).check(
        tmp_path, "packet",
        {"lean": {"target": "Declared", "source": "missing.lean"},
         "python": {"test": "missing/test_example.py", "result": "PASS"}},
    )
    assert measurement.calls == 1
    assert findings == [
        Finding("packet", "CONTROL_REFUSAL", "Lean target measurement refused at fixture: Owned failure-routing control")
    ]


def test_dangling_target_keeps_source_then_python_finding_order_without_measurement(tmp_path):
    write(tmp_path, "lean4/lakefile.lean", "lean_lib Declared\n")
    findings = ResolvabilityChecker(NoMeasurement()).check(
        tmp_path, "packet",
        {"lean": {"target": "NotDeclared", "source": "missing.lean"},
         "python": {"test": "missing/test_example.py", "result": "PASS"}},
    )
    assert [finding.kind for finding in findings] == ["DANGLING_TARGET", "DANGLING_SOURCE", "DANGLING_TEST"]
