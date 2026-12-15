"""Typed primary outcomes retain native evidence and reject contradictory wires."""

import base64
import copy
import hashlib
import json
import os
import tempfile
from pathlib import Path

import pytest
from pydantic import ValidationError

from omega_engine_woland.domain.native_gate_check import (
    EMPIRICAL_GATE_IDS,
    PRIMARY_GATE_IDS,
    NativePrimaryGateReceipt,
    native_response_semantics,
    validate_native_primary_outcome,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import (
    _host,
    _invoke,
    bind_native_gate_check,
)

ROOT = Path(__file__).resolve().parents[2]


@pytest.fixture(scope="module")
def native_samples(tmp_path_factory):
    binary = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST", str(
        ROOT / "target/oev1rc/debug/omega_symbol_game.exe")))
    host, identity, captures = _host(bind_native_gate_check(binary_path=binary))
    original_temp = tempfile.tempdir
    tempfile.tempdir = str(tmp_path_factory.mktemp("native-wire"))
    rows = {}
    try:
        payloads = [(gate_id, gate_id, {}) for gate_id in (*PRIMARY_GATE_IDS, *EMPIRICAL_GATE_IDS)]
        clean = {"pipeline_stage": 1, "prior_stage_status": "PASS", "has_mock_injection": False,
                 "skipped_checks": [], "suppressed_errors": []}
        payloads += [("pass", "PFP-12-PILATE", clean),
                     ("unicode-numbers", "PFP-12-PILATE", {**clean,
                         "context": "café \U0001f600 \x7f", "telemetry": [1e-05, -0.0, 1e+20, 1.0]}),
                     ("refuse", "PFP-12-PILATE", {**clean, "has_mock_injection": True}),
                     ("bad-profile", "PFP-07-THE-MASTER", {"kernel_profile": 42})]
        for key, gate_id, payload in payloads:
            request = {"operation": "gate_evaluate", "gate_id": gate_id,
                       "payload": payload, "history_edges": []}
            response = _invoke(host, request)
            rows[key] = (request, response, captures[-1], identity)
        return rows
    finally:
        tempfile.tempdir = original_temp


def test_all_compiled_primary_and_empirical_outcomes_round_trip(native_samples):
    statuses = set()
    for request, response, capture, binary in native_samples.values():
        assert response["success"] is True and response["result"]["refusal"] is None
        wire = response["result"]["outcome"]
        parsed = NativePrimaryGateReceipt.model_validate(wire)
        assert parsed.model_dump(mode="json", by_alias=True, exclude_unset=True) == wire
        validate_native_primary_outcome(request, response)
        native_response_semantics(capture, request, response, binary)
        statuses.add(parsed.status)
    assert statuses == {"PASS", "HOLD", "REFUSE"}


def test_exported_schema_names_every_compiled_gate():
    schema = NativePrimaryGateReceipt.model_json_schema()
    assert schema["properties"]["gate_id"]["enum"] == [*PRIMARY_GATE_IDS, *EMPIRICAL_GATE_IDS]
    assert schema["properties"]["schema"]["const"] == "woland.pfp.gate-receipt.v1"
    assert schema["additionalProperties"] is False


@pytest.mark.parametrize("updates", [
    {"gate_id": "PFP-UNKNOWN"}, {"status": "BLOCKED"}, {"witness": None},
    {"refusal_code": "GATE_WITNESS_UNMEASURED"}, {"can_authorize": True},
    {"can_authorize": 0}, {"general_theorem_verified": True},
    {"diagnostic_only": False}, {"diagnostic_only": 1},
    {"authority_effect": "Authorized"}, {"input_sha256": "bad"},
    {"input_digest_profile": "sorted-json"}, {"extra_field": "ignored?"},
])
def test_contradictory_pass_is_not_a_typed_gate_outcome(native_samples, updates):
    wire = native_samples["pass"][1]["result"]["outcome"]
    with pytest.raises(ValidationError):
        NativePrimaryGateReceipt.model_validate({**wire, **updates})


def test_hold_and_refusal_are_not_interchangeable(native_samples):
    hold = native_samples["PFP-01-HELLA"][1]["result"]["outcome"]
    assert hold["status"] == "HOLD"
    for updates in ({"witness": {}}, {"refusal_code": None},
                    {"refusal_code": "COUNTEREXAMPLE"}, {"status": "REFUSE"}):
        with pytest.raises(ValidationError):
            NativePrimaryGateReceipt.model_validate({**hold, **updates})


@pytest.mark.parametrize("field,value", [
    ("gate_id", "PFP-13-WOLAND"), ("input_sha256", "sha256:" + "0" * 64),
    ("kernel_profile", "not-requested"),
])
def test_binding_checked_even_if_retained_stdout_is_rehashed(native_samples, field, value):
    request, original, capture, binary = native_samples["pass"]
    response, changed_capture = copy.deepcopy(original), dict(capture)
    response["result"]["outcome"][field] = value
    raw = json.dumps(response).encode()
    changed_capture["stdout_base64"] = base64.b64encode(raw).decode("ascii")
    changed_capture["stdout_sha256"] = hashlib.sha256(raw).hexdigest()
    with pytest.raises(ValueError, match="NATIVE_GATE_OUTCOME_BINDING_MISMATCH"):
        native_response_semantics(changed_capture, request, response, binary)


def test_invalid_profile_evidence_survives_typed_refusal(native_samples):
    request, response, _, _ = native_samples["bad-profile"]
    wire = response["result"]["outcome"]
    assert wire["status"] == "REFUSE" and wire["kernel_profile"] == 42
    validate_native_primary_outcome(request, response)
    changed = copy.deepcopy(response)
    changed["result"]["outcome"]["kernel_profile"] = "replaced"
    with pytest.raises(ValueError, match="NATIVE_GATE_OUTCOME_BINDING_MISMATCH"):
        validate_native_primary_outcome(request, changed)
