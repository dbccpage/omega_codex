"""Receipt custody and candidate-check emission falsifiers (AuthorityEffect: None)."""

from __future__ import annotations

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.circuit import (
    WolandGateReceiptV1,
    WolandSevenActCircuit,
)
from omega_engine_woland.domain.models import WolandBoutReceiptV1


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


@pytest.mark.parametrize(
    "fields",
    [
        {
            "coda_potential_phi1": "0",
            "coda_closure_gamma2": "1/3",
            "carrier_degree": 1,
            "lggr_joint_kernel_status": "ZERO_ON_DECLARED_CARRIER",
        },
        {
            "coda_potential_phi1": "0.0",
            "coda_closure_gamma2": "0",
            "carrier_degree": 1,
            "lggr_joint_kernel_status": "ZERO_ON_DECLARED_CARRIER",
        },
        {"carrier_degree": True},
        {"ddc_trace_hash": "pretend"},
        {"lggr_joint_kernel_status": "CERTIFIED"},
        {"authority_effect": "Promote"},
    ],
)
def test_gate_rejects_laundered_metadata(fields) -> None:
    with pytest.raises((TypeError, ValueError)):
        WolandGateReceiptV1("r", "p", "i", "o", "OPEN_RESIDUAL", **fields)


def test_preflight_has_no_algorithm_evidence() -> None:
    gate = WolandSevenActCircuit(fail_preflight=True).execute()
    assert gate.gate_status == "NOT_RUN"
    assert not gate.is_completed_gated_run
    assert gate.ddc_trace_hash is gate.carrier_degree is None
    assert gate.lggr_joint_kernel_status == "NOT_MEASURED"


@pytest.mark.parametrize("status", ["AUTHORIZED", "ABLATED_WOULD_AUTHORIZE"])
@pytest.mark.parametrize("measured", [False, True])
def test_live_gate_rejects_retired_bout_statuses(status, measured) -> None:
    fields = ({"coda_potential_phi1": "1", "coda_closure_gamma2": "0",
               "lggr_joint_kernel_status": "OPEN_RESIDUAL", "carrier_degree": 1}
              if measured else {})
    with pytest.raises(ValueError, match="LEGACY_BOUT_GATE_STATUS"):
        WolandGateReceiptV1("r", "p", "i", "o", status, **fields)


def test_current_passed_gate_requires_exact_joint_zero() -> None:
    gate = WolandGateReceiptV1("r", "p", "i", "o", "CHECK_PASSED",
        coda_potential_phi1="0", coda_closure_gamma2="0",
        lggr_joint_kernel_status="ZERO_ON_DECLARED_CARRIER", carrier_degree=1)
    assert gate.gate_status == "CHECK_PASSED"
    with pytest.raises(ValueError, match="exact joint zero"):
        WolandGateReceiptV1("r", "p", "i", "o", "CHECK_PASSED",
            coda_potential_phi1="1", coda_closure_gamma2="0",
            lggr_joint_kernel_status="OPEN_RESIDUAL", carrier_degree=1)


@pytest.mark.parametrize("degree", [0, 2])
@pytest.mark.parametrize("receipt_kind", ["gate", "bout"])
def test_measured_receipt_cannot_launder_cochain_degree(degree: int, receipt_kind: str) -> None:
    with pytest.raises(ValueError, match="cochain degree one"):
        if receipt_kind == "gate":
            WolandGateReceiptV1(
                "r",
                "p",
                "i",
                "o",
                "OPEN_RESIDUAL",
                coda_potential_phi1="1/3",
                coda_closure_gamma2="0",
                lggr_joint_kernel_status="OPEN_RESIDUAL",
                carrier_degree=degree,
            )
        else:
            WolandBoutReceiptV1(
                "task",
                "receipt",
                "BOUNDED_RESIDUAL",
                "candidate",
                phi1="1/3",
                gamma2="0",
                measurement_status="MEASURED",
                lggr_joint_kernel_status="OPEN_RESIDUAL",
                carrier_degree=degree,
            )
