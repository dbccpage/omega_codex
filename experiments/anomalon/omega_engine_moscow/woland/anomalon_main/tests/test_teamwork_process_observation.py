"""Real direct-child observations under explicit synthetic operator fixture trust."""
import hashlib
import json
import os
import sys
import time
from pathlib import Path

import pytest
from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_woland.infrastructure.teamwork_intelligence_host import _execute_recheck, bind_acceptance
from omega_engine_woland.use_cases.teamwork import TeamworkAction

PROFILE = "woland.host-process.v1"
JEREMY = "PFP-15-JEREMY"
APHRANIUS = "PFP-20-APHRANIUS"


def checker_action(tmp_path, *, exit_code=0):
    checker = tmp_path / "checker.py"
    checker.write_text("import sys\nsys.stdout.buffer.write(b'actual\\xffstdout')\n"
        "sys.stderr.buffer.write(b'actual\\xfestderr')\nraise SystemExit(" + str(exit_code) + ")\n")
    output = tmp_path / "candidate.txt"
    output.write_text("Actual software artifact, distinct from proposal prose")
    accepted = bind_acceptance("process.fixture-checker.v1", (sys.executable, str(checker)),
                              source_paths=(checker,))
    return TeamworkAction(action_id="actual-recheck", run_id="actual-process-run", kind="recheck",
        objective="Observe original checker execution", instructions="Execute the bound checker",
        candidate="Descriptive proposal, independently bound from file bytes", initial_task_id="actual-task",
        checker_id=accepted.checker_id, check_command=accepted.operation, check_source_id=accepted.source_id,
        check_source_paths=accepted.check_source_paths, artifacts={str(output): hashlib.sha256(output.read_bytes()).hexdigest()},
        workflow_version="omega.woland.teamwork.v3", role_id="host_acceptance", communication="host")


def native(request):
    host = RustSymbolGameHost(binary=Path(os.environ["OMEGA_SYMBOL_GAME_HOST"]))
    result = host.invoke_runtime_with_file("woland_support", request, file_action="woland_support_file")
    assert result.is_ok, result
    return result.unwrap()["result"]


def test_real_checker_requires_authenticated_process_capability(tmp_path):
    result = _execute_recheck(checker_action(tmp_path))
    assert result.check.exit_status == 0
    # A real unsigned check is not a caller-authenticated gate witness.
    gate = native({"operation": "gate_evaluate", "gate_id": JEREMY,
        "payload": {"process_profile": PROFILE}, "history_edges": []})
    assert gate["outcome"]["status"] == "HOLD", gate
    catalog = native({"operation": "gate_schemas"})["outcome"]
    assert PROFILE in catalog["primary_and_empirical"].get("process_profiles", [])


def observer_config(tmp_path):
    from cryptography.hazmat.primitives import serialization
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from omega_engine_woland.infrastructure.teamwork_process_observation import (
        bind_process_observer_config, observer_source_digest,
    )

    # Test-only generated key/trust; the application never creates them.
    private = Ed25519PrivateKey.generate()
    pem = tmp_path / "fixture-private.pem"
    pem.write_bytes(private.private_bytes(serialization.Encoding.PEM,
        serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
    public = private.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    policy = tmp_path / "fixture-policy.json"
    now = int(time.time())
    policy.write_text(json.dumps({"schema_version": "omega.eis.trust-policy.v1",
        "trust_domain": "synthetic-process-fixture-only", "keys": [{"issuer": "fixture-process-host",
        "key_id": "fixture-key", "public_key_hex": public.hex(), "purposes": ["observation"],
        "scopes": [PROFILE], "not_before": now - 60, "not_after": now + 3600,
        "max_lifetime_seconds": 300, "revoked": False,
        "observer_source_digest": observer_source_digest()}]}))
    config = tmp_path / "operator.json"
    config.write_text(json.dumps({"schema_version": "woland.process-observer-config.v1",
        "policy_path": str(policy), "policy_sha256": hashlib.sha256(policy.read_bytes()).hexdigest(),
        "issuer": "fixture-process-host", "key_id": "fixture-key", "private_key_path": str(pem),
        "private_key_sha256": hashlib.sha256(pem.read_bytes()).hexdigest(), "lifetime_seconds": 300,
        "observer_source_digest": observer_source_digest()}))
    return bind_process_observer_config(config)


def observed_action(tmp_path, *, exit_code=0):
    from omega_engine_woland.domain.native_gate_check import NativeGateCheck

    action = checker_action(tmp_path, exit_code=exit_code).model_copy(update={
        "native_gate_check": NativeGateCheck(process_observer=observer_config(tmp_path))})
    checked = _execute_recheck(action)
    gate_action = action.model_copy(update={"kind": "native_gates", "action_id": "next-native-checkpoint",
        "native_host_observations": ({"check": checked.check.model_dump(mode="json"),
            "action_id": checked.action_id, "process_observations": checked.metadata["process_observations"]},)})
    return action, checked, gate_action


@pytest.mark.parametrize("gate_id", [JEREMY, APHRANIUS])
def test_actual_signed_child_bytes_pass_only_matching_native_gate(tmp_path, gate_id):
    from omega_engine_woland.infrastructure.teamwork_process_observation import process_gate_payload

    action, result, gate_action = observed_action(tmp_path)
    payload = process_gate_payload(gate_action, gate_id, now=int(time.time()))
    raw = bytes.fromhex(payload["process_observation"]["record_hex"])
    record = json.loads(raw)
    assert bytes.fromhex(record["stdout_hex"]) == b"actual\xffstdout"
    assert bytes.fromhex(record["stderr_hex"]) == b"actual\xfestderr"
    assert record["requested_argv"] == list(action.check_command)
    assert record["argv"][0] == record["executable_path"]
    assert record["candidate_sha256"] == "sha256:" + hashlib.sha256(action.candidate.encode()).hexdigest()
    assert record["candidate_sha256"] not in dict(record["artifacts"]).values()
    assert result.check.output_sha256 == hashlib.sha256(b"actual\xffstdout\n--- stderr ---\nactual\xfestderr").hexdigest()
    outcome = native({"operation": "gate_evaluate", "gate_id": gate_id, "payload": payload,
        "history_edges": []})
    assert outcome["refusal"] is None and outcome["outcome"]["status"] == "PASS", outcome
    assert outcome["outcome"]["can_authorize"] is False
    assert b"PRIVATE KEY" not in json.dumps(result.model_dump(mode="json")).encode()


def test_nonzero_actual_child_is_signed_but_never_a_success(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_process_observation import process_gate_payload

    _, checked, action = observed_action(tmp_path, exit_code=3)
    assert checked.check.exit_status == 3 and checked.findings
    result = native({"operation": "gate_evaluate", "gate_id": APHRANIUS,
        "payload": process_gate_payload(action, APHRANIUS, now=int(time.time())), "history_edges": []})
    assert result["outcome"]["status"] == "REFUSE"
    assert result["outcome"]["refusal_code"] == "PROCESS_EXECUTION_FAILED"


def test_candidate_transplant_and_forged_signature_cannot_pass(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_process_observation import process_gate_payload

    _, _, action = observed_action(tmp_path)
    with pytest.raises(ValueError, match="PROCESS_OBSERVATION_BINDING_MISMATCH"):
        process_gate_payload(action.model_copy(update={"candidate": "A changed descriptive proposal"}),
            JEREMY, now=int(time.time()))
    payload = process_gate_payload(action, JEREMY, now=int(time.time()))
    payload = json.loads(json.dumps(payload))
    payload["process_observation"]["signed"]["attestation"]["signature_hex"] = "00" * 64
    outcome = native({"operation": "gate_evaluate", "gate_id": JEREMY, "payload": payload, "history_edges": []})
    assert outcome["outcome"]["status"] == "REFUSE"
    assert outcome["outcome"]["refusal_code"] == "EIS_AUTH_BAD_SIGNATURE"


def test_existing_unsigned_latest_check_does_not_reuse_older_signed_check(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_process_observation import process_gate_payload

    _, checked, action = observed_action(tmp_path)
    latest = {"check": checked.check.model_dump(mode="json"), "action_id": "unsigned-later-check"}
    action = action.model_copy(update={"native_host_observations": (*action.native_host_observations, latest)})
    payload = process_gate_payload(action, JEREMY, now=int(time.time()))
    assert "process_observation" not in payload
    assert native({"operation": "gate_evaluate", "gate_id": JEREMY,
        "payload": payload, "history_edges": []})["outcome"]["status"] == "HOLD"


def test_replay_projection_never_resigns_or_needs_private_bytes(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_process_observation import process_gate_payload

    _, _, action = observed_action(tmp_path)
    now = int(time.time())
    initial = process_gate_payload(action, APHRANIUS, now=now)
    Path(action.native_gate_check.process_observer.private_key_path).unlink()
    replay = process_gate_payload(action, APHRANIUS, now=now)
    assert replay == initial
    assert native({"operation": "gate_evaluate", "gate_id": APHRANIUS,
        "payload": replay, "history_edges": []})["outcome"]["status"] == "PASS"


def test_changed_policy_refuses_before_any_subprocess(tmp_path, monkeypatch):
    from omega_engine_woland.domain.native_gate_check import NativeGateCheck
    from omega_engine_woland.infrastructure import teamwork_intelligence_host as host

    action = checker_action(tmp_path).model_copy(update={
        "native_gate_check": NativeGateCheck(process_observer=observer_config(tmp_path))})
    Path(action.native_gate_check.process_observer.policy_path).write_text("{}")
    monkeypatch.setattr(host.subprocess, "run", lambda *a, **k: pytest.fail("dispatched after trust drift"))
    with pytest.raises(ValueError, match="PROCESS_OBSERVER_FILE_CHANGED"):
        _execute_recheck(action)


def test_timeout_is_unavailable_without_minted_observation(tmp_path):
    from omega_engine_woland.domain.native_gate_check import NativeGateCheck

    action = checker_action(tmp_path)
    checker = Path(action.check_command[1])
    checker.write_text("import time\ntime.sleep(2)\n")
    acceptance = bind_acceptance(action.checker_id, action.check_command, source_paths=(checker,))
    action = action.model_copy(update={"check_source_id": acceptance.source_id,
        "check_source_paths": acceptance.check_source_paths,
        "native_gate_check": NativeGateCheck(process_observer=observer_config(tmp_path))})
    observed = _execute_recheck(action, timeout=0.01)
    assert observed.blocked and observed.check is None
    assert observed.metadata["failure_code"] == "CHECK_UNAVAILABLE"
    assert "process_observations" not in observed.metadata


def test_optional_config_absence_preserves_legacy_wire_and_check(tmp_path):
    from omega_engine_woland.domain.native_gate_check import NativeGateCheck

    assert "process_observer" not in NativeGateCheck().model_dump(mode="json")
    result = _execute_recheck(checker_action(tmp_path))
    assert result.check.exit_status == 0 and "process_observations" not in result.metadata


def test_post_return_policy_drift_retains_bytes_and_blocks_old_signed_success(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure import teamwork_intelligence_host as host
    from omega_engine_woland.infrastructure.teamwork_process_observation import process_gate_payload

    original, _, gate_action = observed_action(tmp_path)
    policy = Path(original.native_gate_check.process_observer.policy_path)
    policy_bytes = policy.read_bytes()
    actual_run = host.subprocess.run

    def returned_then_drift(*args, **kwargs):
        returned = actual_run(*args, **kwargs)
        policy.write_text("{}")
        return returned

    monkeypatch.setattr(host.subprocess, "run", returned_then_drift)
    failed = _execute_recheck(original.model_copy(update={"action_id": "second-real-check"}))
    assert failed.blocked and failed.check is None
    assert failed.metadata["post_execution_failure"] == "PROCESS_OBSERVER_FILE_CHANGED"
    raw = failed.metadata["process_capture"]
    assert raw["exit_code"] == 0 and raw["direct_child_completed"] is True
    assert bytes.fromhex(raw["stdout_hex"]) == b"actual\xffstdout"
    assert bytes.fromhex(raw["stderr_hex"]) == b"actual\xfestderr"
    assert "process_observations" not in failed.metadata
    policy.write_bytes(policy_bytes)
    sentinel = {"check": None, "action_id": failed.action_id, "process_capture": raw}
    gate_action = gate_action.model_copy(update={
        "native_host_observations": (*gate_action.native_host_observations, sentinel)})
    payload = process_gate_payload(gate_action, JEREMY, now=int(time.time()))
    assert "process_observation" not in payload


def test_actual_native_replay_survives_observer_upgrade_without_resigning(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure import teamwork_process_observation as observer
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_episode_admission, execute_host_action
    from omega_engine_woland.infrastructure.teamwork_native_gates import (
        bind_native_gate_check, execute_native_gates, replay_native_gate_reference,
    )
    from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run, run_hella_check
    from omega_engine_woland.tests.teamwork_support import role_observation
    from omega_engine_woland.use_cases.teamwork import next_action, observe

    basis = checker_action(tmp_path)
    config = observer_config(tmp_path)
    acceptance = bind_acceptance(basis.checker_id, basis.check_command,
        source_paths=tuple(basis.check_source_paths))
    selection = bind_native_gate_check(binary_path=Path(os.environ["OMEGA_SYMBOL_GAME_HOST"]),
        process_observer=config, receipt_directory=tmp_path / "native")
    run = create_teamwork_run(basis.objective, run_id=basis.run_id, acceptance_check=acceptance,
        native_gate_check=selection)
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    while (action := next_action(run)).phase != "native_post":
        if action.communication == "deterministic":
            result = run_hella_check(action)
        elif action.communication == "host":
            result = execute_host_action(run, action)
        else:
            result = role_observation(action, content=basis.candidate if action.kind == "build" else "Fixture review",
                artifacts=basis.artifacts if action.kind == "build" else None)
        run = observe(run, result)
    result = execute_native_gates(run, action)
    assert not result.blocked, result.summary
    reference = result.metadata["native_gate_receipt"]
    upgraded = tmp_path / "upgraded-observer"
    upgraded.mkdir()
    original_owner = Path(observer.__file__).parent
    for name in ("teamwork_process_observation.py", "teamwork_intelligence_host.py"):
        (upgraded / name).write_bytes((original_owner / name).read_bytes() + b"\n# Synthetic subsequent source upgrade\n")
    monkeypatch.setattr(observer, "__file__", str(upgraded / "teamwork_process_observation.py"))
    assert observer.observer_source_digest() != config.observer_source_digest
    with pytest.raises(ValueError, match="PROCESS_OBSERVER_SOURCE_CHANGED"):
        observer.process_gate_payload(action, JEREMY, now=int(time.time()))
    Path(config.private_key_path).unlink()
    full = replay_native_gate_reference(action, reference)
    outcomes = {row["gate_id"]: row["response"]["result"]["outcome"]["status"] for row in full["results"]}
    assert outcomes[JEREMY] == outcomes[APHRANIUS] == "PASS"
    assert full["observation_time_utc"] >= 0 and full["authority_effect"] == "None"
