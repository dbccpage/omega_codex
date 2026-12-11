"""Diagnostic gate scans are not Retinue role-flow traversals."""

import copy
import hashlib
import json
import os
import sys
import time
from pathlib import Path

import pytest

from omega_engine_woland.domain.native_gate_check import INTERGATE_ENDPOINTS, INTERGATE_IDS, NativeGateCheck
from omega_engine_woland.infrastructure import teamwork_native_gates as gates
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import fixture_acceptance
from omega_engine_woland.tests.teamwork_support import role_observation
from omega_engine_woland.tests.teamwork_support import fixture_host_observation
from omega_engine_woland.infrastructure.teamwork_retinue import run_hella_check
from omega_engine_woland.use_cases.teamwork import TeamworkBrief, next_action, observe, resume_teamwork


def current_action():
    run = create_teamwork_run("Retain the finite Pilot 035 task", run_id="gate-history-control",
        acceptance_check=fixture_acceptance(), native_gate_check=NativeGateCheck(),
        forge_organization=False)
    return next_action(run).model_copy(update={"feedback_policy": "semantic_digestion_v2"})


def transition(*, traversal=False):
    source, target = INTERGATE_ENDPOINTS[4]
    return {"source_gate": source, "target_gate": target,
            "attempted": True, "role_flow_traversal": traversal}


def test_second_diagnostic_scan_does_not_invent_a_repeated_role_traversal():
    previous = {"transitions": [transition()]}
    history = gates._transition_history(previous, history_profile="actual-role-traversals-v1")
    rows = list(gates._requests(current_action(), {"gates": {}}, history, observation_time=123))
    urgency = next(row for row in rows if row["gate_id"] == INTERGATE_IDS[4])
    edge = "->".join(INTERGATE_ENDPOINTS[4])
    assert urgency["history_edges"].count(edge) == 1
    assert "residual_descent_observed" not in urgency["payload"]


def test_actual_repeated_traversal_remains_in_native_input_without_invented_descent():
    previous = {"transitions": [transition(traversal=True)]}
    history = gates._transition_history(previous, history_profile="actual-role-traversals-v1")
    rows = list(gates._requests(current_action(), {"gates": {}}, history, observation_time=123))
    urgency = next(row for row in rows if row["gate_id"] == INTERGATE_IDS[4])
    edge = "->".join(INTERGATE_ENDPOINTS[4])
    assert urgency["history_edges"].count(edge) == 2
    assert "residual_descent_observed" not in urgency["payload"]


def test_legacy_scan_history_stays_available_for_exact_historical_replay():
    previous = {"transitions": [transition()]}
    expected = ["->".join(INTERGATE_ENDPOINTS[4])]
    assert gates._transition_history(previous, history_profile="legacy-diagnostic-scan-v1") == expected
    # Older records without an explicit traversal classification retain their
    # preexisting history; this repair does not relabel unknown provenance.
    del previous["transitions"][0]["role_flow_traversal"]
    assert gates._transition_history(previous, history_profile="actual-role-traversals-v1") == expected


@pytest.mark.parametrize("profile", [None, "unknown", 1])
def test_unknown_history_profile_is_refused(profile):
    with pytest.raises(ValueError, match="NATIVE_GATE_HISTORY_PROFILE_INVALID"):
        gates._transition_history({"transitions": []}, history_profile=profile)


@pytest.mark.parametrize("profile", [None, "actual-role-traversals-v1"])
def test_replay_uses_the_retained_batch_history_profile(monkeypatch, profile):
    receipt = {} if profile is None else {"history_profile": profile}
    selected = []
    monkeypatch.setattr(gates, "validate_native_gate_receipt", lambda *args: None)
    monkeypatch.setattr(gates, "_validate_host_facts", lambda *args: None)

    def read_inputs(action, **kwargs):
        selected.append(kwargs["history_profile"])
        raise RuntimeError("stop before native execution")

    monkeypatch.setattr(gates, "_inputs", read_inputs)
    with pytest.raises(RuntimeError, match="stop before native execution"):
        gates.replay_native_gate_receipt(current_action(), receipt)
    assert selected == [profile or "legacy-diagnostic-scan-v1"]


def test_native_urgency_gate_keeps_real_repetition_refusal_after_scan_repair():
    """Use the real native predicate, with actual host catalog-read timing."""
    root = Path(__file__).resolve().parents[2]
    binary = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST",
        str(root / "target/oev1rc/debug/omega_symbol_game.exe")))
    started = time.time_ns() // 1_000_000
    selected = gates.bind_native_gate_check(binary_path=binary)
    host, _, _ = gates._host(selected)
    gates._catalog(gates._invoke(host, {"operation": "gate_schemas"}),
                   expected_profile="pfp-intergates-source-v1")
    completed = time.time_ns() // 1_000_000
    assert completed - started >= 1
    facts = {"verification": {"started_ms": started, "completed_ms": completed, "minimum_buffer_ms": 1}}
    outcomes = []
    for profile, previous in (
        ("actual-role-traversals-v1", {"transitions": [transition()]}),
        ("actual-role-traversals-v1", {"transitions": [transition(traversal=True)]}),
        ("legacy-diagnostic-scan-v1", {"transitions": [transition()]}),
    ):
        history = gates._transition_history(previous, history_profile=profile)
        request = next(row for row in gates._requests(current_action(), {"gates": {}}, history,
            observation_time=int(time.time()), host_facts=facts) if row["gate_id"] == INTERGATE_IDS[4])
        outcomes.append(gates._invoke(host, request)["result"]["outcome"])
    assert outcomes[0]["status"] == "PASS"
    assert [row["refusal_code"] for row in outcomes[1:]] == ["INTERGATE_DESCENT_UNMEASURED"] * 2


def captured_prompt_facts():
    # Shape-valid fixture prose is UNVERIFIED; only its captured/reconstructed
    # PFP transport is under test, never a scientific task acceptance.
    run = create_teamwork_run("Transport café and 日本語 without losing fields", run_id="prompt-transport-control",
        historical_v3=True, acceptance_check=fixture_acceptance(),
        brief=TeamworkBrief(density_dimension=128, forge_organization=False))
    run = observe(run, run_hella_check(next_action(run)))
    run = observe(run, role_observation(next_action(run)))
    action = next_action(run).model_copy(update={"native_gate_check": NativeGateCheck()})
    return action, gates._host_facts(run, action, int(time.time_ns() // 1_000_000))


def natasha_request(action, facts, supplied=None):
    document = {"gates": {} if supplied is None else {"PFP-14-NATASHA": supplied}}
    return next(row for row in gates._requests(action, document, [], observation_time=123,
        host_facts=facts) if row["gate_id"] == "PFP-14-NATASHA")


def test_natasha_consumes_actual_capture_and_independently_reconstructed_fields():
    action, facts = captured_prompt_facts()
    assert facts["schema_version"] == "woland.native-host-facts.v2"
    gates._validate_host_facts(action, facts)
    payload = natasha_request(action, facts)["payload"]
    captured = facts["last_pfp"]["observation"]["metadata"]["pfp_prepared_prompts"]
    assert json.loads(payload["origin_payload_utf8"]) == captured
    assert payload["origin_payload_utf8"] == payload["payload_utf8"]
    assert payload["origin_coordinates"] == ["system", "user", "response_schema", "binding"]
    assert payload["retained_coordinates"] == payload["origin_coordinates"]
    assert payload["serialization_profile"] == "woland.pfp-prepared-prompt.compact-utf8-json.v1"
    assert payload["transport_scope"] == "captured PFP preparation versus independent reconstruction; provider delivery unobserved"


def test_natasha_leaves_historical_facts_and_operator_witnesses_unchanged():
    action, facts = captured_prompt_facts()
    legacy = {**facts, "schema_version": "woland.native-host-facts.v1"}
    legacy.pop("prompt_transport", None)
    gates._validate_host_facts(action, legacy)
    assert set(natasha_request(action, legacy)["payload"]) == {"_woland_scene"}
    supplied = {"snapshot_id": "explicit operator snapshot"}
    assert natasha_request(action, facts, supplied)["payload"]["snapshot_id"] == supplied["snapshot_id"]
    assert "origin_payload_utf8" not in natasha_request(action, facts, supplied)["payload"]


def test_prompt_capture_tampering_is_rejected_before_native_dispatch():
    action, facts = captured_prompt_facts()
    tampered = copy.deepcopy(facts)
    tampered["last_pfp"]["observation"]["metadata"]["pfp_prepared_prompts"]["user"] += " altered"
    with pytest.raises(ValueError, match="PFP_PREPARED_PROMPT_MISMATCH"):
        gates._validate_host_facts(action, tampered)
    changed_coordinate = copy.deepcopy(facts)
    changed_coordinate["prompt_transport"]["retained_coordinates"].remove("response_schema")
    with pytest.raises(ValueError, match="NATIVE_GATE_PROMPT_TRANSPORT_CHANGED"):
        gates._validate_host_facts(action, changed_coordinate)


def test_native_natasha_rejects_changed_bytes_and_dropped_coordinates():
    action, facts = captured_prompt_facts()
    root = Path(__file__).resolve().parents[2]
    binary = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST",
        str(root / "target/oev1rc/debug/omega_symbol_game.exe")))
    host, _, _ = gates._host(gates.bind_native_gate_check(binary_path=binary))
    request = natasha_request(action, facts)
    clean = gates._invoke(host, request)["result"]["outcome"]
    assert clean["status"] == "PASS" and clean["can_authorize"] is False
    changed = copy.deepcopy(request)
    changed["payload"]["payload_utf8"] += " changed"
    changed["payload"]["payload_checksum"] = "sha256:" + hashlib.sha256(
        changed["payload"]["payload_utf8"].encode()).hexdigest()
    dropped = copy.deepcopy(request)
    dropped["payload"]["retained_coordinates"].remove("response_schema")
    dropped["payload"]["dropped_coordinates"] = ["response_schema"]
    for harmful in (changed, dropped):
        outcome = gates._invoke(host, harmful)["result"]["outcome"]
        assert outcome["status"] == "REFUSE"
        assert outcome["refusal_code"] == "CONTEXT_TRANSPORT_CORRUPTED"


def test_v4_explicit_successor_retains_ancestor_native_batches_and_rejects_scope_tampering(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure import teamwork_intelligence_host as host_owner

    # Native predicates/receipts below really execute. The DDC and role fixtures
    # only drive the pure coordinator to a stopped state for this scope control.
    monkeypatch.setattr(host_owner, "_current_source", lambda action: None)
    checker = tmp_path / "checker.py"
    checker.write_text("print('finite fixture only')\n", encoding="utf-8")
    root = Path(__file__).resolve().parents[2]
    binary = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST",
        str(root / "target/oev1rc/debug/omega_symbol_game.exe")))
    selected = gates.bind_native_gate_check(binary_path=binary, receipt_directory=tmp_path / "native")
    original = host_owner.bind_acceptance("finite.fixture.v1", (sys.executable, str(checker)),
        source_paths=(checker,))
    run = create_teamwork_run("Retain task and ancestor native checks", run_id="v4-successor-control",
        acceptance_check=original, native_gate_check=selected, max_actions=7,
        brief=TeamworkBrief(forge_organization=False))
    while (action := next_action(run)) is not None:
        if action.kind == "native_gates":
            observed = gates.execute_native_gates(run, action)
            assert not observed.blocked, observed.summary
        elif action.communication == "host":
            observed = fixture_host_observation(action)
        else:
            observed = role_observation(action)
        run = observe(run, observed)
    assert run.work_status == "partial"
    parent = tmp_path / "parent.json"
    parent.write_text(run.model_dump_json(), encoding="utf-8")
    retained = parent.read_bytes()
    successor = host_owner.bind_acceptance(original.checker_id,
        (sys.executable, str(checker), "explicit-child-state"), source_paths=(checker, parent))
    continued = resume_teamwork(run, parent_state_path=str(parent),
        parent_state_sha256=hashlib.sha256(retained).hexdigest(), reason="Explicit current-state wrapper",
        additional_actions=12, acceptance_successor=successor)
    current = next_action(continued)
    assert current.acceptance_predecessors == (original,)
    gates.validate_native_gate_context(current)
    with pytest.raises(ValueError, match="NATIVE_GATE_SCOPE_CHANGED"):
        gates.validate_native_gate_context(current.model_copy(update={"acceptance_predecessors": ()}))
    wrong_source = original.model_copy(update={"check_source_paths": {str(checker): "0" * 64}})
    with pytest.raises(ValueError, match="NATIVE_GATE_SCOPE_CHANGED"):
        gates.validate_native_gate_context(current.model_copy(update={"acceptance_predecessors": (wrong_source,)}))
    changed_batch = copy.deepcopy(current.native_gate_batches)
    changed_batch[0]["scope"]["check_source_id"] = "0" * 64
    with pytest.raises(ValueError, match="NATIVE_GATE_REFERENCE_MISMATCH"):
        gates.validate_native_gate_context(current.model_copy(update={"native_gate_batches": changed_batch}))
    assert parent.read_bytes() == retained
