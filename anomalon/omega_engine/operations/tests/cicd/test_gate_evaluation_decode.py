"""The decode seam refuses a native gate receipt that says PASS with a non-pass verdict."""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.domain.cicd import (
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
    LocalCiVerdict,
)
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import _evaluation_from_receipt

_EMPTY = {"advisory_findings": [], "quarantine_residuals": []}


def test_pass_status_with_fail_verdict_is_refused() -> None:
    with pytest.raises(LocalCiReceiptError) as error:
        _evaluation_from_receipt({"status": "PASS", "verdict": "PREFLIGHT_FAIL", **_EMPTY})
    assert error.value.code is LocalCiReceiptErrorCode.VERIFIER_ADAPTER_UNAVAILABLE
    assert "non-pass verdict" in str(error.value)


def test_fail_status_keeps_native_code() -> None:
    with pytest.raises(LocalCiReceiptError) as error:
        _evaluation_from_receipt(
            {
                "status": "FAIL",
                "code": "REQUIRED_GATE_NONPASS",
                "detail": "required gate rule_gate_v1 did not pass",
                "verdict": "PREFLIGHT_FAIL",
            }
        )
    assert error.value.code is LocalCiReceiptErrorCode.REQUIRED_GATE_NONPASS


@pytest.mark.parametrize(
    "verdict",
    [LocalCiVerdict.PREFLIGHT_PASS, LocalCiVerdict.PREFLIGHT_PASS_WITH_ADVISORY_FINDINGS],
)
def test_pass_verdicts_decode(verdict: LocalCiVerdict) -> None:
    evaluation = _evaluation_from_receipt({"status": "PASS", "verdict": verdict.value, **_EMPTY})
    assert evaluation.verdict is verdict
