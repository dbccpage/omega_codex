"""The host check reads a typed receipt and may run past 300 s (Woland review B8, B10).

Before this change, on main 7657dc54:

- ``recheck --timeout-seconds`` refused anything above 300, so a dfthcsos
  candidate had to be generated outside the run and only checked inside it
  (VQCC E2);
- the resource-check configuration refused ``timeout_ms`` above 300 000;
- the host check passed any verifier that exited 0, whatever its receipt said
  (VQCC E3, E10).

The receipt decision is made by the Rust gate ``woland_check_gate``; these tests
drive the real binary through the real CLI. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_woland.domain.native_gate_check import ResourceCheckConfig
from omega_engine_woland.entrypoints.teamwork_cli import main
from omega_engine_woland.infrastructure import teamwork_check_gate as gate_module
from omega_engine_woland.infrastructure.teamwork_check_gate import (
    MAX_HOST_CHECK_SECONDS,
    resolve_check_allowance,
)
from omega_engine_woland.tests.test_teamwork_ide_gate import advance_to_build, raw_reply
from omega_engine_woland.use_cases.teamwork import TeamworkObservation

CRATES = Path(__file__).resolve().parents[2] / "omega_engine" / "crates_rs"


def _gate_binary() -> Path | None:
    if os.environ.get(gate_module.GATE_ENV):
        return Path(os.environ[gate_module.GATE_ENV])
    target = Path(os.environ.get("CARGO_TARGET_DIR") or CRATES / "target")
    name = "woland_check_gate.exe" if os.name == "nt" else "woland_check_gate"
    found = target / "debug" / name
    return found if found.is_file() else None


GATE = _gate_binary()
needs_gate = pytest.mark.skipif(
    GATE is None, reason="prerequisite: cargo build -p omega_woland --bin woland_check_gate "
                         "(or set OMEGA_WOLAND_CHECK_GATE)")


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def _contract(tmp_path, require, timeout_ms=60_000) -> Path:
    path = tmp_path / "contract.json"
    path.write_text(json.dumps({
        "schema_version": "omega.woland.check-output-contract.v1",
        "contract_id": "test.receipt.v1", "timeout_ms": timeout_ms, "max_stdout_bytes": 65536,
        "stdout_format": "json-object", "require": require}))
    return path


def _drive_to_recheck(tmp_path, capsys, verifier, contract):
    state, reply, sidecar = tmp_path / "state.json", tmp_path / "reply.json", tmp_path / "host.json"
    assert main(["start", "--objective", "Generate and check a candidate", "--state", str(state),
        "--run-id", "gated", "--checker-id", "gated-fixture.v1", "--historical-v3",
        "--check-output-contract", str(contract), "--check-gate", str(GATE),
        "--check-command", "sh", "-c", verifier]) == 0
    report = advance_to_build(state, json.loads(capsys.readouterr().out), tmp_path, capsys)
    artifact = tmp_path / "candidate.txt"
    artifact.write_text("candidate source")
    sidecar.write_text(TeamworkObservation(action_id=report["next_action"]["action_id"],
        worker="host", summary="File readback",
        artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}).model_dump_json())
    reply.write_bytes(raw_reply(report, "Concrete candidate"))
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply),
        "--host-result", str(sidecar)]) == 0
    report = json.loads(capsys.readouterr().out)
    while report["next_action"]["kind"] == "review":
        reply.write_bytes(raw_reply(report, {"summary": "Reviewed", "findings": []}))
        assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 0
        report = json.loads(capsys.readouterr().out)
    assert report["next_action"]["kind"] == "recheck"
    return state


def _last_check(state):
    observed = json.loads(state.read_text())["observations"][-1]
    receipt = json.loads(bytes.fromhex(observed["metadata"]["checker_capture"]["stdout_hex"]))
    return observed, receipt


@needs_gate
def test_an_exit_zero_verifier_whose_receipt_fails_is_a_failed_check(tmp_path, capsys):
    contract = _contract(tmp_path, [{"pointer": "/status", "equals": "PASS"}])
    state = _drive_to_recheck(tmp_path, capsys, "printf '{\"status\":\"FAIL\"}'; exit 0", contract)
    assert main(["recheck", "--state", str(state)]) == 0
    capsys.readouterr()
    observed, receipt = _last_check(state)
    assert observed["check"]["exit_status"] == 1
    assert observed["findings"] == ["Original task check failed: exit 1"]
    assert receipt["gate_outcome"] == "CHECK_OUTPUT_REFUSED"
    assert receipt["verifier"]["exit_code"] == 0
    assert receipt["reason"].startswith("RECEIPT_FIELD_MISMATCH")


@needs_gate
def test_a_generator_runs_inside_the_check_and_its_receipt_must_name_its_own_file(tmp_path, capsys, monkeypatch):
    contract = _contract(tmp_path, [
        {"pointer": "/status", "equals": "PASS"},
        {"pointer": "/submission_sha256", "equals_sha256_of_file": "submission.bin"}])
    generate = ("printf 'generated bytes' > submission.bin; "
                "printf '{\"status\":\"PASS\",\"submission_sha256\":\"%s\"}' "
                "\"$(sha256sum submission.bin | cut -d' ' -f1)\"")
    monkeypatch.chdir(tmp_path)
    state = _drive_to_recheck(tmp_path, capsys, generate, contract)
    assert main(["recheck", "--state", str(state)]) == 0
    capsys.readouterr()
    observed, receipt = _last_check(state)
    assert observed["check"]["exit_status"] == 0, receipt
    assert receipt["gate_outcome"] == "CHECK_OUTPUT_CONFIRMED"
    assert (tmp_path / "submission.bin").read_bytes() == b"generated bytes"
    # The declared 60 s contract sized the allowance: 60 + 30 s grace, recorded.
    assert observed["metadata"]["host_check_timeout_seconds"] == 90


@needs_gate
def test_the_gate_and_contract_are_bound_and_a_changed_contract_is_refused(tmp_path, capsys):
    contract = _contract(tmp_path, [{"pointer": "/status", "equals": "PASS"}])
    state = _drive_to_recheck(tmp_path, capsys, "printf '{\"status\":\"FAIL\"}'", contract)
    sources = json.loads(state.read_text())["acceptance_check"]["check_source_paths"]
    assert str(GATE.absolute()) in sources and str(contract) in sources
    contract.write_text(contract.read_text().replace('"PASS"', '"FAIL"'))
    before = state.read_bytes()
    assert main(["recheck", "--state", str(state)]) == 2
    assert f"ARTIFACT_CHANGED: {contract}" in capsys.readouterr().out
    assert state.read_bytes() == before


@needs_gate
def test_an_allowance_below_the_declared_one_is_refused_before_the_check_runs(tmp_path, capsys):
    contract = _contract(tmp_path, [{"pointer": "/status", "equals": "PASS"}], timeout_ms=1_800_000)
    state = _drive_to_recheck(tmp_path, capsys, "touch ran; printf '{\"status\":\"PASS\"}'", contract)
    before = state.read_bytes()
    assert main(["recheck", "--state", str(state), "--timeout-seconds", "300"]) == 2
    assert "CHECK_ALLOWANCE_BELOW_DECLARED" in capsys.readouterr().out
    assert state.read_bytes() == before
    assert not (tmp_path / "ran").exists()


def test_the_host_allowance_reaches_one_hour_and_no_further():
    ungated = SimpleNamespace(check_command=("python", "-c", "pass"), check_source_paths={})
    assert resolve_check_allowance(ungated, None) == 60
    # main 7657dc54: argparse choices=range(1, 301) refused this.
    assert resolve_check_allowance(ungated, 1800) == 1800
    assert MAX_HOST_CHECK_SECONDS == 3630
    assert resolve_check_allowance(ungated, MAX_HOST_CHECK_SECONDS) == MAX_HOST_CHECK_SECONDS
    for bad in (0, MAX_HOST_CHECK_SECONDS + 1, True, 1.5):
        with pytest.raises(ValueError, match="CHECK_ALLOWANCE_INVALID"):
            resolve_check_allowance(ungated, bad)


def test_a_gate_invocation_whose_files_are_not_bound_is_refused():
    action = SimpleNamespace(check_command=("/x/woland_check_gate", "--contract", "/x/c.json", "--", "v"),
                             check_source_paths={"/x/c.json": "0" * 64})
    with pytest.raises(ValueError, match="CHECK_GATE_UNBOUND.*/x/woland_check_gate"):
        resolve_check_allowance(action, None)
    malformed = SimpleNamespace(check_command=("/x/woland_check_gate", "--describe", "a", "b", "c"),
                                check_source_paths={})
    with pytest.raises(ValueError, match="CHECK_GATE_COMMAND_INVALID"):
        resolve_check_allowance(malformed, None)


def test_the_resource_sandbox_admits_the_declared_hour():
    fields = {"sandbox_binary_path": "sandbox", "sandbox_binary_sha256": "0" * 64,
              "memory_limit_bytes": 1 << 28, "max_output_bytes": 1 << 20}
    # main 7657dc54: le=300_000.
    assert ResourceCheckConfig(timeout_ms=1_800_000, **fields).timeout_ms == 1_800_000
    with pytest.raises(ValueError):
        ResourceCheckConfig(timeout_ms=3_600_001, **fields)


def test_start_refuses_a_gate_without_a_contract_and_writes_nothing(tmp_path, capsys):
    state = tmp_path / "state.json"
    assert main(["start", "--objective", "x", "--state", str(state), "--checker-id", "c.v1",
        "--historical-v3", "--check-gate", str(tmp_path / "woland_check_gate"),
        "--check-command", sys.executable, "-c", "pass"]) == 2
    assert "CHECK_OUTPUT_CONTRACT_REQUIRED" in capsys.readouterr().out
    assert not state.exists()


@needs_gate
def test_start_refuses_an_invalid_contract_or_a_clarification_policy(tmp_path, capsys):
    state = tmp_path / "state.json"
    bad = tmp_path / "bad.json"
    bad.write_text('{"schema_version": "omega.woland.check-output-contract.v1"}')
    assert main(["start", "--objective", "x", "--state", str(state), "--checker-id", "c.v1",
        "--historical-v3", "--check-output-contract", str(bad), "--check-gate", str(GATE),
        "--check-command", sys.executable, "-c", "pass"]) == 2
    assert "CHECK_OUTPUT_CONTRACT_INVALID" in capsys.readouterr().out
    good = _contract(tmp_path, [{"pointer": "/status", "equals": "PASS"}])
    assert main(["start", "--objective", "x", "--state", str(state), "--checker-id", "c.v1",
        "--historical-v3", "--clarification-policy", "strict-query-v1",
        "--check-output-contract", str(good), "--check-gate", str(GATE),
        "--check-command", sys.executable, "-c", "pass"]) == 2
    assert "CHECK_OUTPUT_CONTRACT_WITH_CLARIFICATION_UNSUPPORTED" in capsys.readouterr().out
    assert not state.exists()
