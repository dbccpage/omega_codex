"""Lazy domain exports; importing Result does not load CI services."""

import importlib

__all__ = (
    "AdvisoryFindingV1",
    "CandidateManifestEntryV1",
    "CandidateManifestV1",
    "CanonicalCandidateManifestV1",
    "EvaluatorAnchorV1",
    "GATE_CATALOG_V3",
    "GateDisposition",
    "GateEvaluationV1",
    "GateId",
    "GateResult",
    "GateRouteV1",
    "GateSpec",
    "GateStatus",
    "LocalCiExecutionReceiptV3",
    "LocalCiInvocationV1",
    "LocalCiReceiptError",
    "LocalCiReceiptErrorCode",
    "LocalCiVerdict",
    "LocalCiVerificationInputsV1",
    "active_gate_specs",
    "load_gate_catalog_yaml",
)


def __getattr__(name):
    if name not in __all__:
        raise AttributeError(name)
    value = getattr(importlib.import_module("anomalon.omega_engine.operations.domain.cicd"), name)
    globals()[name] = value
    return value
