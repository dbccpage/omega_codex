"""Operational unavailability is not a pilot kill result. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import importlib.util
import sys
from pathlib import Path

import pytest

from omega_engine_applications.wdp_products.kernel import adapter
from omega_engine_applications.wdp_products.kernel.contracts import ReceiptRecord, TypedRefusal
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal


class ReplyHost:
    def __init__(self, mode):
        self.mode = mode
        self.calls = []

    def invoke_runtime(self, action, payload):
        self.calls.append((action, payload))
        assert action == "wdp_certificate_check"
        if self.mode == "transport":
            return Err(Refusal("HOST_NOT_FOUND", "unavailable", __name__))
        if self.mode == "malformed":
            return Ok([])
        if self.mode == "native-refused":
            return Ok({"success": False, "error": "request unavailable"})
        result = {
            "checker_profile": adapter.CHECKER_PROFILE,
            "checker_source_sha256": hashlib.sha256(adapter.CHECKER_SOURCE.read_bytes()).hexdigest(),
            "model_digest": adapter.model_json_digest(payload["model"]),
            "certificate_digest": adapter.model_json_digest(payload["certificate"]),
            "authority_effect": "None",
            "check": {"accepted": True, "claim": "WIN_OPTIMAL", "initial_value": "3",
                      "model_digest": adapter.model_json_digest(payload["model"])},
        }
        if self.mode == "binding":
            result["checker_profile"] = "stale-profile"
        if self.mode == "bad-certificate":
            result["check"] = {"accepted": False, "reason": "original model or task binding mismatch"}
        return Ok({"success": True, "result": result})


def configured_report(monkeypatch, mode, checker_source=None):
    host = ReplyHost(mode)
    checker = adapter.WdpCertificateChecker(host, **(
        {"checker_source": checker_source} if checker_source is not None else {}
    ))
    monkeypatch.setattr(adapter, "WdpCertificateChecker", lambda: checker)
    return adapter.evaluate_pilot_kernel_kill_conditions(), host


@pytest.mark.parametrize("mode", ["transport", "malformed", "binding", "native-refused"])
def test_operational_refusals_leave_pilot_kill_undecided(monkeypatch, mode):
    report, host = configured_report(monkeypatch, mode)
    assert report["kill_no_finite_arena"] is None
    assert report["kill_receipts_unreplayed"] is False
    assert report["any_kill_condition_holds"] is None
    assert report["native_check_status"] == "UNAVAILABLE"
    assert report["native_check_failures"] == report["check_receipt"].failures
    assert report["check_receipt"].accepted is False
    assert isinstance(report["receipt_record"], ReceiptRecord)
    assert len(host.calls) == 1


def test_missing_checker_source_is_unknown_without_contacting_host(monkeypatch, tmp_path):
    report, host = configured_report(monkeypatch, "accepted", tmp_path / "missing.rs")
    assert report["kill_no_finite_arena"] is None
    assert report["kill_receipts_unreplayed"] is False
    assert report["any_kill_condition_holds"] is None
    assert report["native_check_status"] == "UNAVAILABLE"
    assert report["native_check_failures"][0].startswith("WDP_NATIVE_UNAVAILABLE:")
    assert host.calls == []


@pytest.mark.parametrize("mode,kill", [("accepted", False), ("bad-certificate", True)])
def test_known_native_results_retain_good_and_bad_certificate_outcomes(monkeypatch, mode, kill):
    report, host = configured_report(monkeypatch, mode)
    assert report["kill_no_finite_arena"] is kill
    assert report["kill_receipts_unreplayed"] is False
    assert report["any_kill_condition_holds"] is kill
    assert report["native_check_status"] == "REPLAYED"
    assert report["native_check_failures"] == ()
    assert len(host.calls) == 1


@pytest.mark.parametrize("mode", ["accepted", "bad-certificate", "transport"])
def test_a_known_custody_kill_dominates_even_when_native_check_is_unknown(monkeypatch, mode):
    class RefusingIssuer:
        def issue(self, *args):
            return TypedRefusal(code="invalid_input", reason="fixture custody refusal")

    monkeypatch.setattr(adapter, "WdpReceiptIssuer", RefusingIssuer)
    report, _host = configured_report(monkeypatch, mode)
    assert report["kill_receipts_unreplayed"] is True
    assert report["any_kill_condition_holds"] is True
    assert report["kill_no_finite_arena"] is (None if mode == "transport" else mode == "bad-certificate")


@pytest.fixture
def kill_witness():
    from omega_engine_applications.wdp_products.kernel import kill_witness
    return kill_witness


@pytest.mark.parametrize("unknown", ["kill_no_finite_arena", "kill_receipts_unreplayed", "any_kill_condition_holds"])
def test_active_witness_cannot_coerce_an_unknown_flag_to_false(kill_witness, monkeypatch, unknown):
    report = {
        "goal_id": "PROD-KERNEL-KILL", "task_id": "pilot", "usable_budget": "3",
        "initial_value": None, "kill_no_finite_arena": False,
        "kill_receipts_unreplayed": False, "any_kill_condition_holds": False,
        "authority_effect": "None",
    }
    report[unknown] = None
    monkeypatch.setattr(kill_witness, "evaluate_pilot_kernel_kill_conditions", lambda: report)
    with pytest.raises(RuntimeError, match="WDP_NATIVE_CHECK_UNAVAILABLE"):
        kill_witness.witness()


def test_tampered_certificate_witness_cannot_treat_unavailability_as_rejection(kill_witness, monkeypatch):
    monkeypatch.setattr(kill_witness, "evaluate_pilot_kernel_kill_conditions", lambda **kwargs: {
        "kill_no_finite_arena": None,
    })
    with pytest.raises(RuntimeError, match="WDP_NATIVE_CHECK_UNAVAILABLE"):
        kill_witness.refuse_tampered_pilot_certificate()


def _stub_tampered_kill_flag(kill_witness, monkeypatch, flag):
    seen = {}

    def evaluate(**kwargs):
        seen["certificate"] = kwargs["certificate"]
        return {"kill_no_finite_arena": flag}

    monkeypatch.setattr(kill_witness, "evaluate_pilot_kernel_kill_conditions", evaluate)
    return seen


def test_tampered_certificate_witness_fails_when_kill_flag_is_false(kill_witness, monkeypatch):
    seen = _stub_tampered_kill_flag(kill_witness, monkeypatch, False)
    with pytest.raises(RuntimeError, match="tampered certificate was not rejected"):
        kill_witness.refuse_tampered_pilot_certificate()
    assert seen["certificate"]["task_id"] == "tampered"


def test_tampered_certificate_witness_accepts_true_kill_flag(kill_witness, monkeypatch):
    seen = _stub_tampered_kill_flag(kill_witness, monkeypatch, True)
    refusal = kill_witness.refuse_tampered_pilot_certificate()
    assert seen["certificate"]["task_id"] == "tampered"
    assert refusal == TypedRefusal(
        code="kill_no_finite_arena",
        reason="tampered certificate rejected by checker",
        authority_effect="None",
    )
