"""Lean source citations identify exact contained regular files, not builds."""

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.controllers import receipt_truth_gate_cli as cli
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate import ResolvabilityChecker


class NoMeasurement:
    def measure(self, root):
        raise AssertionError("Source-only citations must not measure Lean targets")


def check(root: Path, reference):
    return ResolvabilityChecker(NoMeasurement()).check(root, "packet", {"lean": {"source": reference}})


@pytest.mark.parametrize("reference", [
    "", " ", False, 0, [], {}, "./proof.lean", "owned/../proof.lean",
    "owned//proof.lean", "owned\\proof.lean", "C:/outside/proof.lean",
    "owned/proof.lean:stream", "owned/proof.lean\n", "owned./proof.lean",
])
def test_invalid_source_spelling_or_type_is_explicitly_refused(tmp_path, reference):
    assert [finding.kind for finding in check(tmp_path, reference)] == ["INVALID_SOURCE_REFERENCE"]


@pytest.mark.parametrize("kind", ["absolute", "escape", "directory"])
def test_existing_outside_file_or_directory_cannot_satisfy_source_citation(tmp_path, kind):
    root = tmp_path / "root"
    root.mkdir()
    outside = tmp_path / "outside.lean"
    outside.write_text("-- Fixture source, never elaborated.\n", encoding="utf-8")
    (root / "directory.lean").mkdir()
    reference = {"absolute": str(outside), "escape": "../outside.lean", "directory": "directory.lean"}[kind]
    expected = "DANGLING_SOURCE" if kind == "directory" else "INVALID_SOURCE_REFERENCE"
    assert [finding.kind for finding in check(root, reference)] == [expected]


def test_exact_root_relative_source_file_is_resolvable(tmp_path):
    source = tmp_path / "owned" / "proof.lean"
    source.parent.mkdir()
    source.write_text("-- This is file-existence evidence only.\n", encoding="utf-8")
    assert check(tmp_path, "owned/proof.lean") == []
    assert check(tmp_path, None) == []


def test_missing_source_retains_dangling_code_and_spurious_suffix_hint(tmp_path):
    (tmp_path / "packet").mkdir()
    findings = check(tmp_path, "packet.lean")
    assert [finding.kind for finding in findings] == ["DANGLING_SOURCE"]
    assert "spurious" in findings[0].detail


def test_strict_cli_refuses_directory_source_and_accepts_exact_file(tmp_path, monkeypatch, capsys):
    packet = tmp_path / "packet"
    packet.mkdir()
    target = tmp_path / "proof.lean"
    target.mkdir()
    receipt = packet / "execution_receipt.yaml"
    receipt.write_text("status: LEAN_UNVERIFIED\nlean:\n  source: proof.lean\n  result: NOT_ATTEMPTED\n", encoding="utf-8")
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(packet), "--strict"]) == 1
    assert "DANGLING_SOURCE" in capsys.readouterr().out
    target.rmdir()
    target.write_text("-- Fixture only.\n", encoding="utf-8")
    assert cli.main(["--path", str(packet), "--strict"]) == 0
    assert "PASS: 0 finding(s)." in capsys.readouterr().out
