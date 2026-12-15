import pytest
from omega_facade import EvidenceCeiling, calculate_metrics
from omega_business_contracts import (
    ContractId,
    ObservedPerformanceTrace,
    observed_trace_to_composition_record,
    ProspectiveObstructionFinding,
    BoundarySufficiencyFinding,
)
from omega_layer_applications import ContractAppService
from omega_layer_infrastructure import InMemoryContractRepository
from omega_layer_presentation import build_default_app


def test_observed_trace_maps_to_composition_record():
    trace = ObservedPerformanceTrace(
        contract=ContractId("c-1"),
        composed_id="c0",
        left_id="l",
        right_id="r",
        local_left_pass=True,
        local_right_pass=True,
        global_pass=False,
    )
    rec = observed_trace_to_composition_record(trace)
    assert rec.composed_trace_id == "c0"

    m = calculate_metrics([rec])
    assert abs(m.lpr - 1.0) < 1e-12
    assert abs(m.gpr - 0.0) < 1e-12
    assert abs(m.ngd - 1.0) < 1e-12


def test_prospective_findings_have_no_authority_effect():
    f = ProspectiveObstructionFinding(
        ContractId("c-1"),
        "Acceptance -> Payment",
        "payment depends on downstream reimbursement not guaranteed by the contract",
        EvidenceCeiling.EMPIRICAL_ORACLE_REQUIRED,
    )
    assert f.evidence_ceiling == EvidenceCeiling.BOUNDARY_CHECKED

    s = BoundarySufficiencyFinding(
        ContractId("c-1"),
        "Acceptance",
        EvidenceCeiling.EXTERNAL_ORACLE_REQUIRED,
    )
    assert s.evidence_ceiling == EvidenceCeiling.BOUNDARY_CHECKED


def test_architecture_layers_integration():
    repo = InMemoryContractRepository()
    svc = ContractAppService(repo)
    c = ContractId("c-1")
    trace = ObservedPerformanceTrace(
        contract=c,
        composed_id="c0",
        left_id="l",
        right_id="r",
        local_left_pass=True,
        local_right_pass=True,
        global_pass=False,
    )
    svc.ingest_trace(trace)
    assert svc.trace_count(c) == 1


def test_presentation_router_smoke():
    app = build_default_app()
    assert app.handle_request("/healthz") == "ok"
    with pytest.raises(ValueError):
        app.handle_request("/unknown")
