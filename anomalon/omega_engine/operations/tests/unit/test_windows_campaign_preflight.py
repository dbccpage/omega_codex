"""Decisive failure cases for Windows preflight evidence, without Cargo builds."""

from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import (
    PreflightError, Recorder, digest, select_toolchain, validate_smoke,
)


def outcomes():
    description = {"authority_effect": "None"}
    positive = {
        "schema_version": "omega.symbol-game.runtime-outcome.v1",
        "authority_effect": "None", "action": "parse_unified_diff",
        "success": True, "error": None,
        "result": {"is_valid": True, "touched_paths": ["src/lib.rs"]},
    }
    negative = {
        "schema_version": "omega.symbol-game.runtime-outcome.v1",
        "authority_effect": "None", "action": "campaign_unknown_action",
        "success": False, "result": None, "error": "unsupported runtime action: campaign_unknown_action",
    }
    return description, positive, negative


def test_independent_expected_smoke_facts():
    validate_smoke(*outcomes())


@pytest.mark.parametrize("index,field,value,refusal", [
    (0, "authority_effect", "Granted", "HOST_DESCRIPTION_AUTHORITY"),
    (1, "action", "other", "HOST_OUTCOME_BINDING"),
    (1, "schema_version", "other", "HOST_OUTCOME_BINDING"),
    (1, "success", 1, "POSITIVE_NATIVE_PARSER_WITNESS"),
    (1, "result", {"is_valid": True, "touched_paths": []}, "POSITIVE_NATIVE_PARSER_WITNESS"),
    (2, "success", True, "NEGATIVE_NATIVE_DISPATCH_WITNESS"),
    (2, "error", "setup failure", "NEGATIVE_NATIVE_DISPATCH_WITNESS"),
    (2, "authority_effect", "Granted", "HOST_OUTCOME_BINDING"),
])
def test_false_success_and_wrong_refusals_are_rejected(index, field, value, refusal):
    values = copy.deepcopy(outcomes())
    values[index][field] = value
    with pytest.raises(PreflightError, match=refusal):
        validate_smoke(*values)


def test_toolchain_selection_does_not_require_global_default():
    installed = "stable-x86_64-pc-windows-msvc\nnightly-x86_64-pc-windows-msvc\n"
    assert select_toolchain(installed, "") == "stable-x86_64-pc-windows-msvc"
    assert select_toolchain(installed, "nightly-x86_64-pc-windows-msvc (default)") == "nightly-x86_64-pc-windows-msvc"


def test_missing_windows_toolchain_is_not_an_install_request():
    with pytest.raises(PreflightError, match="NO_UNAMBIGUOUS_INSTALLED_WINDOWS_TOOLCHAIN"):
        select_toolchain("stable-x86_64-unknown-linux-gnu\n", "")


def test_failed_producer_keeps_exit_code_and_output(tmp_path: Path):
    recorder = Recorder(tmp_path, dict(os.environ))
    with pytest.raises(PreflightError, match="producer: 7"):
        recorder.run("producer", [sys.executable, "-c", "print('observed'); raise SystemExit(7)"], tmp_path)
    record = recorder.records[0]
    assert record["exit_code"] == 7
    assert record["stdout_sha256"] == digest((tmp_path / "producer.stdout.log").read_bytes())
    assert b"observed" in (tmp_path / "producer.stdout.log").read_bytes()


def test_missing_producer_is_not_a_build_failure(tmp_path: Path):
    recorder = Recorder(tmp_path, dict(os.environ))
    with pytest.raises(PreflightError, match="PRODUCER_UNAVAILABLE"):
        recorder.run("missing", [str(tmp_path / "not-a-command.exe")], tmp_path)
    assert recorder.records[0]["exit_code"] is None
    assert recorder.records[0]["failure"] == "PRODUCER_UNAVAILABLE"


@pytest.mark.parametrize("checkpoint", ["preflight_001", "preflight_002"])
def test_shipped_native_receipt_has_replayable_outputs_and_source_binding(checkpoint):
    root = Path(__file__).resolve().parents[5]
    evidence = root / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign" / checkpoint
    receipt = json.loads((evidence / "receipt.json").read_text(encoding="utf-8"))
    assert receipt["status"] == "PASS"
    assert receipt["authority_effect"] == "None"
    assert receipt["tracked_dirty"] is False
    assert receipt["untracked_paths"] == []
    commands = receipt["commands"]
    assert [row["name"] for row in commands] == [
        "installed-toolchains", "rustc-version", "cargo-version", "native-build",
        "host-description", "positive-parser", "negative-dispatch",
    ]
    for row in commands:
        assert row["exit_code"] == 0 and row["failure"] is None
        for stream in ("stdout", "stderr"):
            assert digest((evidence / f"{row['name']}.{stream}.log").read_bytes()) == row[f"{stream}_sha256"]
        if row["stdin_sha256"] is not None:
            assert digest((evidence / f"{row['name']}.stdin.json").read_bytes()) == row["stdin_sha256"]
    def committed(path):
        return subprocess.run(
            ["git", "cat-file", "-p", f"{receipt['source_commit']}:{path}"],
            cwd=root, capture_output=True, check=True,
        ).stdout
    assert digest(committed("anomalon/omega_engine/operations/use_cases/verification/windows_campaign_preflight.py")) == receipt["runner_sha256"]
    assert digest(committed("omega_engine/crates_rs/Cargo.lock")) == receipt["lockfiles"]["omega_engine/crates_rs/Cargo.lock"]
    validate_smoke(*(json.loads((evidence / f"{name}.stdout.log").read_bytes()) for name in (
        "host-description", "positive-parser", "negative-dispatch"
    )))
