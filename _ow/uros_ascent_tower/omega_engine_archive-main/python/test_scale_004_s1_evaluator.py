"""SCALE-004 S1 — evaluator factory interface + host-judge adapter.

Invariants:
- not LLM promotion
- promotes always False
- PASS does not claim GlobalGreen
- default host bind uses stage5 skip (diagnostic SKIP)
"""

from __future__ import annotations

import pytest

from omega_factory_interfaces.adapters.oears_evaluator import (
    OearsEvaluatorAdapter,
    stage5_skip_judge,
)
from omega_factory_interfaces.evaluator import (
    CallableEvaluator,
    EvaluatorReport,
    EvaluatorRequest,
    always_fail_judge,
    always_pass_judge,
)
from omega_factory_interfaces.types import AUTHORITY_EFFECT, FactoryInterfaceError


def test_evaluator_request_refuses_llm_promotion_kind() -> None:
    with pytest.raises(FactoryInterfaceError, match="refused"):
        EvaluatorRequest(
            target_id="t1",
            gate_id="g1",
            evidence_kind="llm_promotion",
        )


def test_evaluator_report_forbids_promotes() -> None:
    req = EvaluatorRequest(target_id="t", gate_id="g")
    with pytest.raises(FactoryInterfaceError, match="promot"):
        EvaluatorReport(
            request=req,
            verdict="PASS",
            promotes=True,
        )


def test_callable_evaluator_pass_no_global_green() -> None:
    ev = CallableEvaluator(always_pass_judge)
    report = ev.evaluate(EvaluatorRequest(target_id="pkg", gate_id="pytest"))
    assert report.verdict == "PASS"
    assert report.promotes is False
    assert report.authority_effect == AUTHORITY_EFFECT
    assert report.claims_global_green is False
    assert report.measurements.get("fixture") is True


def test_callable_evaluator_fail_preserves_residuals() -> None:
    ev = CallableEvaluator(always_fail_judge)
    report = ev.evaluate(
        EvaluatorRequest(
            target_id="pkg",
            gate_id="pytest",
            residual_open_ids=("OPEN-X",),
        )
    )
    assert report.verdict == "FAIL"
    assert "OPEN-X" in report.residual_open_ids
    assert report.promotes is False


def test_evaluator_report_rejects_bad_verdict() -> None:
    req = EvaluatorRequest(target_id="t", gate_id="g")
    with pytest.raises(FactoryInterfaceError, match="verdict"):
        EvaluatorReport(request=req, verdict="MAYBE")


def test_oears_evaluator_default_stage5_skip() -> None:
    adapter = OearsEvaluatorAdapter()
    report = adapter.evaluate(
        EvaluatorRequest(target_id="paper-x", gate_id="stage5_on_demand")
    )
    assert report.verdict == "SKIP"
    assert report.promotes is False
    assert report.authority_effect == AUTHORITY_EFFECT
    assert report.claims_global_green is False
    assert "stage5_receipt" in report.measurements


def test_oears_evaluator_injectable_judge() -> None:
    adapter = OearsEvaluatorAdapter(judge=always_pass_judge)
    report = adapter.evaluate(EvaluatorRequest(target_id="t", gate_id="hash"))
    assert report.verdict == "PASS"
    assert report.promotes is False


def test_stage5_skip_judge_direct() -> None:
    verdict, detail, meas = stage5_skip_judge(
        EvaluatorRequest(target_id="t", gate_id="g")
    )
    assert verdict == "SKIP"
    assert "stage5" in detail.lower() or "skip" in detail.lower()
    assert "stage5_receipt" in meas


def test_oears_evaluator_describe() -> None:
    desc = OearsEvaluatorAdapter().describe()
    assert desc.interface_id == "evaluator"
    assert desc.authority_effect == AUTHORITY_EFFECT
    assert desc.claims_global_green is False
