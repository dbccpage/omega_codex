"""Strict receipt-shape controls for the production receipt truth CLI."""
from pathlib import Path

import pytest
import yaml

from anomalon.omega_engine.operations.controllers import receipt_truth_gate_cli as cli
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate import (
    ConsistencyChecker,
    ResolvabilityChecker,
)

BAD_SHAPES = (
    "", "# comments only\n", "null\n", "false\n", "0\n", '""\n',
    "[]\n", "[unrelated]\n", "true\n", "7\n", "unrelated\n", "{}\n",
)
HONEST = (
    "status: LEAN_UNVERIFIED\n"
    "lean:\n  target: NONE\n  result: NOT_ATTEMPTED\n"
    "claims:\n  example: unverified\n"
)
BAD_NESTED = tuple(
    f"status: PASS\n{arm}: {value}\n"
    for arm in ("lean", "python", "rust")
    for value in ("missing/test_x.py", "[{result: FAIL}]", "null", "false", "0")
) + ("unrelated: value\n", "packet: name\n", "metadata: {note: only}\n", "surprise: []\n")


def receipt(root: Path, packet: str, content: str) -> Path:
    folder = root / packet
    folder.mkdir()
    (folder / "execution_receipt.yaml").write_text(content, encoding="utf-8")
    return folder


@pytest.mark.parametrize("content", BAD_SHAPES)
def test_strict_cli_rejects_every_empty_or_nonmapping_receipt(tmp_path, monkeypatch, capsys, content):
    folder = receipt(tmp_path, "packet", content)
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(folder), "--strict"]) == 1
    assert "MALFORMED_RECEIPT" in capsys.readouterr().out


def test_strict_cli_keeps_valid_abstention_receipt_accepted(tmp_path, monkeypatch, capsys):
    folder = receipt(tmp_path, "packet", HONEST)
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(folder), "--strict"]) == 0
    output = capsys.readouterr().out
    assert "PASS: 0 finding(s)." in output
    assert "MALFORMED_RECEIPT" not in output


def test_valid_abstention_may_retain_extension_metadata(tmp_path, monkeypatch, capsys):
    folder = receipt(tmp_path, "packet", HONEST + "metadata: {note: retained extension}\n")
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(folder), "--strict"]) == 0
    assert "PASS: 0 finding(s)." in capsys.readouterr().out


def test_strict_cli_keeps_yaml_parse_error_refused(tmp_path, monkeypatch, capsys):
    folder = receipt(tmp_path, "packet", "[\n")
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(folder), "--strict"]) == 1
    assert "UNPARSEABLE" in capsys.readouterr().out


def test_good_receipt_does_not_mask_bad_shape(tmp_path, monkeypatch, capsys):
    receipt(tmp_path, "good", HONEST)
    receipt(tmp_path, "bad", "[unrelated]\n")
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(tmp_path), "--strict"]) == 1
    assert "MALFORMED_RECEIPT" in capsys.readouterr().out


@pytest.mark.parametrize("content", BAD_NESTED)
def test_strict_cli_rejects_bad_arm_types_and_unknown_only_mappings(tmp_path, monkeypatch, capsys, content):
    folder = receipt(tmp_path, "packet", content)
    monkeypatch.setattr(cli, "repo_root", lambda: tmp_path)
    assert cli.main(["--path", str(folder), "--strict"]) == 1
    assert "MALFORMED_RECEIPT" in capsys.readouterr().out


@pytest.mark.parametrize("content", BAD_NESTED)
@pytest.mark.parametrize("checker_name", ["consistency", "resolvability"])
def test_direct_checker_cannot_silently_skip_bad_receipt_shape(tmp_path, content, checker_name):
    class NoMeasurement:
        def measure(self, root):
            raise AssertionError("Malformed input must not trigger target measurement")

    data = yaml.safe_load(content)
    checker = ConsistencyChecker() if checker_name == "consistency" else ResolvabilityChecker(NoMeasurement())
    findings = checker.check("packet", data) if checker_name == "consistency" else checker.check(tmp_path, "packet", data)
    assert [finding.kind for finding in findings] == ["MALFORMED_RECEIPT"]
