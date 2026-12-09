"""Tests for CicdController and the protocol verdict the controller no longer fakes."""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.controllers.cicd_controller import (
    CicdController,
    CicdVerificationController,
    LocalCiController,
)
from anomalon.omega_engine.operations.domain import cicd as protocol
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    evaluate_gate_results,
)


def _manifest() -> protocol.CanonicalCandidateManifestV1:
    base = "a" * 40
    head = "b" * 40
    return protocol.CanonicalCandidateManifestV1(
        base_oid=base,
        head_oid=head,
        entries=(),
    )


def test_cicd_controller_catalog_info():
    controller = CicdController()
    info = controller.api_get_catalog_info()
    assert "gate_catalog_sha256" in info or "catalog_sha256" in info
    assert info.get("active_gates_count", info.get("active_gate_count", 0)) >= 1


def test_evaluate_gate_results_refuses_an_empty_result_set():
    with pytest.raises(protocol.LocalCiReceiptError) as caught:
        evaluate_gate_results((), candidate_manifest=_manifest())
    assert caught.value.code is protocol.LocalCiReceiptErrorCode.EMPTY_RESULTS


def test_controller_aliases_share_the_catalog_interface():
    info = CicdVerificationController().api_get_catalog_info()
    same = LocalCiController().api_get_catalog_info()
    assert info["gate_catalog_sha256"] == same["gate_catalog_sha256"]
    assert info["active_gates_count"] == same["active_gates_count"]
    assert info["active_gates_count"] >= 1
