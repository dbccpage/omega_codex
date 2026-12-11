"""The gate summary is a native projection; Python transports and compares.

Goldens are digests of summaries over retained ``woland.native-gate-batch``
receipts. They were frozen from the retired Python derivation, which agreed
with the native operation on all 123 tracked receipts at the time of the port.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import omega_engine_woland  # noqa: F401  (registers the native support port)
from omega_engine_woland.domain import native
from omega_engine_woland.domain.native_gate_check import native_digest, native_gate_summary

ROOT = Path(__file__).resolve().parents[2]
CAMPAIGN = ROOT / "_ic/darpa/woland/calibration/opus55_fable51_campaign_01"
GOLDEN = {
    "p1_wol_haiku55_baseline/state.native-gates/"
    "a1fb27df65253609a3908a99dae8faea32cf5520732a2d7ded7e7fffab948a49.json": (
        "aa9a8d319b7feb95b201a5704c5b3fadd25b9b50fe4dfb23dbe12d2140769e5c", False, True, 34),
    "y2_preset_cheap_falsifiers_review_graph_claims/state.native-gates/"
    "f161f7e7667628134d9f1011d08b5430aca5302b6f8556772dedb54af7fa498f.json": (
        "ce4be2120766b1bfbd6ad2e9f721f65227d2b3368230def21362955992b6911c", False, True, 1),
}
SCOPE = ["PFP-01-HELLA", "PFP-02-KOROVIEV", "PFP-IG-01-FLOW-BAND"]


def _pass_row(gate_id):
    return {"gate_id": gate_id, "response": {"success": True,
            "result": {"refusal": None, "outcome": {"status": "PASS", "refusal_code": None}}}}


def _edge(passed):
    return {"intergate_id": "PFP-IG-01-FLOW-BAND", "source_gate": "PFP-01-HELLA",
            "target_gate": "PFP-02-KOROVIEV", "source_status": "PASS", "edge_status": "PASS",
            "target_status": "PASS", "attempted": True, "admitted": True,
            "diagnostic_path_passed": passed, "extra": "dropped"}


def _scoped(**overrides):
    receipt = {"schema_version": "woland.native-gate-batch.v2",
               "applicability": {"required": SCOPE, "not_applicable": ["X"], "deferred": []},
               "results": [_pass_row(gate) for gate in SCOPE], "transitions": [_edge(True)]}
    receipt.update(overrides)
    return receipt


@pytest.mark.parametrize("relative", sorted(GOLDEN))
def test_retained_batch_receipts_match_their_frozen_summaries(relative):
    receipt = json.loads((CAMPAIGN / relative).read_text(encoding="utf-8"))
    digest, all_pass, complete, residuals = GOLDEN[relative]
    summary = native_gate_summary(receipt)
    assert (summary["all_pass"], summary["coverage_complete"], len(summary["residuals"])) == (
        all_pass, complete, residuals)
    assert native_digest(summary) == digest


def test_a_scoped_batch_with_every_gate_and_path_passing_is_all_pass():
    summary = native_gate_summary(_scoped())
    assert summary["all_pass"] is True and summary["coverage_complete"] is True
    assert summary["missing"] == [] and summary["observed"] == SCOPE
    assert summary["not_applicable"] == ["X"] and summary["deferred"] == []
    assert "extra" not in summary["transitions"][0]
    assert summary["authority_effect"] == "None"


def test_a_failed_path_or_a_missing_edge_is_not_all_pass():
    assert native_gate_summary(_scoped(transitions=[_edge(False)]))["all_pass"] is False
    assert native_gate_summary(_scoped(transitions=[]))["all_pass"] is False


def test_unavailable_refused_and_held_rows_are_residuals_with_their_codes():
    rows = [
        {"gate_id": "PFP-01-HELLA", "response": {"success": False, "error": "HOST_DOWN"}},
        {"gate_id": "PFP-02-KOROVIEV", "response": {"success": True, "result": {
            "refusal": {"code": "GATE_INPUT_INVALID", "message": "m"}}}},
        {"gate_id": "PFP-IG-01-FLOW-BAND", "response": {"success": True, "result": {
            "refusal": None, "outcome": {"status": "HOLD", "refusal_code": "WAIT"}}}},
    ]
    summary = native_gate_summary(_scoped(results=rows))
    assert summary["residuals"] == [
        {"gate_id": "PFP-01-HELLA", "status": "UNAVAILABLE", "code": "HOST_DOWN"},
        {"gate_id": "PFP-02-KOROVIEV", "status": "REFUSE", "code": "GATE_INPUT_INVALID"},
        {"gate_id": "PFP-IG-01-FLOW-BAND", "status": "HOLD", "code": "WAIT"},
    ]
    assert summary["all_pass"] is False and summary["coverage_complete"] is True


def test_an_absent_receipt_requires_all_thirty_five_gates_and_never_passes():
    summary = native_gate_summary(None)
    assert len(summary["required"]) == 35 and summary["missing"] == summary["required"]
    assert summary["coverage_complete"] is False and summary["all_pass"] is False


def test_an_incomplete_execution_is_not_coverage_complete():
    summary = native_gate_summary(_scoped(execution_complete=False))
    assert summary["coverage_complete"] is False and summary["all_pass"] is False


def test_a_reference_receipt_returns_its_retained_summary_unchanged():
    retained = {"required": [], "all_pass": False, "marker": 7}
    receipt = {"schema_version": "woland.native-gate-reference.v1", "summary": retained}
    assert native_gate_summary(receipt) == retained


@pytest.mark.parametrize("receipt", [
    _scoped(transitions=[_edge(1)]),
    _scoped(execution_complete="yes"),
    _scoped(results=[{"gate_id": 7, "response": {"success": False}}]),
    _scoped(results=[{"gate_id": "PFP-01-HELLA", "response": {"success": False, "error": {"a": 1}}}]),
    {"schema_version": "woland.native-gate-batch.v2"},
    {"schema_version": "woland.native-gate-reference.v1"},
    [],
])
def test_a_malformed_receipt_is_refused_natively_not_coerced(receipt):
    with pytest.raises(ValueError, match="NATIVE_GATE_SUMMARY_INPUT_INVALID"):
        native_gate_summary(receipt)


def test_an_unregistered_support_port_fails_closed(monkeypatch):
    monkeypatch.setattr(native, "_DEFAULT_NATIVE_SUPPORT_PORT", None)
    with pytest.raises(ValueError, match="NATIVE_SUPPORT_PORT_UNREGISTERED"):
        native_gate_summary(None)
