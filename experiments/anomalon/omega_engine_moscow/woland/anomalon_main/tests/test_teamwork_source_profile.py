"""Pure host-selection controls; actual native predicates have separate controls."""
import pytest

from omega_engine_woland.domain.native_gate_check import (
    EMPIRICAL_GATE_IDS,
    INTERGATE_IDS,
    PRIMARY_GATE_IDS,
    NativeGateCheck,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import _catalog, _requests
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import fixture_acceptance
from omega_engine_woland.use_cases.teamwork import IntelligenceRead, next_action

PROFILE = "pfp-intergates-source-v1"


def action(policy):
    run = create_teamwork_run("Keep original task", run_id="host-profile-fixture",
        acceptance_check=fixture_acceptance(), native_gate_check=NativeGateCheck())
    return next_action(run).model_copy(update={"feedback_policy": policy})


def test_fresh_requests_select_source_contract_and_host_owned_basis():
    current = action("semantic_digestion_v2")
    gate = INTERGATE_IDS[-1]
    supplied = {"task_id": "foreign", "source_digest": "foreign", "candidate_content": "foreign",
        "now": 999, "trust_policy": {"operator_fixture": "pinned before work"}}
    requests = list(_requests(current, {"gates": {gate: supplied}}, [], observation_time=123))
    payload = next(row["payload"] for row in requests if row["gate_id"] == gate)
    assert payload["contract_profile"] == PROFILE
    assert payload["task_id"] == current.initial_task_id
    assert payload["source_digest"] == "sha256:" + current.check_source_id
    assert payload["candidate_content"] == current.candidate and payload["now"] == 123
    assert payload["trust_policy"] == supplied["trust_policy"]
    assert all(row["payload"]["contract_profile"] == PROFILE for row in requests
        if row["gate_id"] in INTERGATE_IDS)


def test_retained_v1_requests_do_not_gain_source_profile_or_clock():
    requests = list(_requests(action("semantic_digestion_v1"), {"gates": {}}, []))
    assert all(set(row["payload"]) == {"_woland_scene"} for row in requests)


def test_source_bound_python_intake_supplies_its_original_identity_once():
    source = IntelligenceRead(initial_task_id="original", source_id="sha256:" + "b" * 64,
        source_locator="pure fixture only")
    current = action("semantic_digestion_v2").model_copy(update={"check_source_id": "", "intelligence": source})
    requests = list(_requests(current, {"gates": {}}, [], observation_time=123))
    assert all(row["payload"]["source_digest"] == source.source_id for row in requests
        if row["gate_id"] in INTERGATE_IDS)


def test_fresh_host_refuses_a_binary_without_source_contract_capability():
    envelope = {"success": True, "result": {"refusal": None, "outcome": {
        "schema_version": "omega.woland.gate-schemas.v1",
        "primary_and_empirical": {"gates": [{"gate_id": gate} for gate in
            (*PRIMARY_GATE_IDS, *EMPIRICAL_GATE_IDS)]}, "intergate_ids": list(INTERGATE_IDS)}}}
    _catalog(envelope)
    with pytest.raises(ValueError, match="NATIVE_INTERGATE_PROFILE_UNAVAILABLE"):
        _catalog(envelope, expected_profile=PROFILE)
    envelope["result"]["outcome"]["intergate_profiles"] = [PROFILE]
    assert _catalog(envelope, expected_profile=PROFILE)["intergate_profiles"] == [PROFILE]
