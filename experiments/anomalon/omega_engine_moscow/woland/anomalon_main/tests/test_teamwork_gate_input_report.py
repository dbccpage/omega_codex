"""The input report explains HOLD by absence and leaves completed predicates alone."""

from omega_engine_woland.domain.native_gate_check import INTERGATE_IDS
from omega_engine_woland.infrastructure import teamwork_native_gates as gates

PROFILE = "pfp-intergates-source-v2"


def test_completed_predicate_keeps_its_diagnostic_when_other_inputs_are_absent(monkeypatch):
    monkeypatch.setattr(gates, "validate_native_gate_receipt", lambda *args, **kwargs: None)
    monkeypatch.setattr(gates, "_validate_host_facts", lambda *args, **kwargs: None)
    monkeypatch.setattr(gates, "classify_primary_gate_batch", lambda *args, **kwargs: {"outcomes": []})

    def receipt(status, code, diagnostics, payload, missing_inputs=None):
        outcome = {"status": status, "refusal_code": code, "diagnostics": diagnostics,
            "contract_profile": PROFILE, "can_authorize": False}
        if missing_inputs is not None:
            outcome["missing_inputs"] = missing_inputs
        return {"host_facts": {"schema_version": "woland.native-host-facts.v3",
            "syntax_preflight": None, "prompt_transport": None, "original_task_check": None},
            "catalog_response": {"result": {"outcome": {"primary_and_empirical": {"gates": []}}}},
            "results": [{"gate_id": INTERGATE_IDS[4], "request": {"payload": payload},
                "response": {"result": {"outcome": outcome}},
                "request_sha256": "request", "response_sha256": "response"}],
            "receipt_sha256": "receipt"}

    urgency = gates.gate_input_report(None, receipt(
        "BLOCKED", "FALSE_URGENCY_INJECTED", "Explicit bypass is a supplied false-urgency observation",
        {"contract_profile": PROFILE, "bypass_gates_requested": True}))["rows"][0]
    assert urgency["reason"] == "Explicit bypass is a supplied false-urgency observation"
    assert urgency["refusal_code"] == "FALSE_URGENCY_INJECTED"
    assert "prompt_text" in urgency["missing_inputs"]
    diverted = gates.gate_input_report(None, receipt(
        "DIVERTED", "CURVATURE_OBSTRUCTION_DETECTED", "Repeated actual edge has no observed residual reduction",
        {"contract_profile": PROFILE, "residual_descent_observed": False}))["rows"][0]
    assert diverted["reason"] == "Repeated actual edge has no observed residual reduction"
    held = gates.gate_input_report(None, receipt(
        "HOLD", "GATE_WITNESS_UNMEASURED", "native diagnostic",
        {"contract_profile": PROFILE}, ["prompt_text", "urgency_indicators"]))["rows"][0]
    assert held["missing_inputs"] == ["prompt_text", "urgency_indicators"]
    assert held["reason"] == "Required measured source observations are absent; no defaults are inferred."
    assert held["malformed_input"] is None
