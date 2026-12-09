"""Use Cases for gate resolution, evaluation, and receipt construction.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/use_cases/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:use_cases:cicd:gate_resolution:v1
Scope fence: Pure application-layer gate route resolution and native receipt orchestration; imports zero infrastructure modules and creates no execution authority.
"""

from __future__ import annotations

import sys
from collections.abc import Mapping, Sequence
from typing import Any, Final

from pydantic import ValidationError

from anomalon.omega_engine.operations.domain.cicd import (
    AdvisoryFindingV1,
    CanonicalCandidateManifestV1,
    GateEvaluationV1,
    GateResult,
    GateSpec,
    GateStatus,
    LocalCiExecutionReceiptV3,
    LocalCiInvocationV1,
    LocalCiVerdict,
    PythonGateRouteV1,
    QuarantinedGateRouteV1,
    QuarantineResidualV1,
    ResolvedGateInvocationV1,
    ToolGateRouteV1,
    _git_oid,
)
from anomalon.omega_engine.operations.domain.cicd.catalog import GATE_CATALOG_V3
from anomalon.omega_engine.operations.domain.cicd.errors import (
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
)
from anomalon.omega_engine.operations.domain.cicd.models import (
    _rehydrate_anchors,
    _rehydrate_gate_spec,
    _rehydrate_invocation,
    _rehydrate_manifest,
    _rehydrate_receipt,
    _rehydrate_result,
    _rehydrate_results,
    _rehydrate_verification_inputs,
    _strict_declared_rehydrate,
)
from anomalon.omega_engine.operations.domain.cicd.protocols import (
    GateEvaluatorProtocol,
    LocalCiSerializerProtocol,
    get_gate_evaluator,
    get_local_ci_serializer,
)

_GATE_REQUEST_SCHEMA = "omega.policy.local_ci_gate_request.v1"


def resolve_gate_invocation(
    gate: GateSpec,
    candidate_manifest: CanonicalCandidateManifestV1,
    *,
    serializer: LocalCiSerializerProtocol | None = None,
) -> ResolvedGateInvocationV1:
    """Resolve one active route using only catalog and exact manifest bytes."""
    gate = _rehydrate_gate_spec(gate)
    candidate_manifest = _rehydrate_manifest(candidate_manifest)
    route = gate.route
    if isinstance(route, QuarantinedGateRouteV1):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.QUARANTINED_ROUTE,
            f"quarantined gate {gate.gate_id!r} has no executable route",
        )
    if isinstance(route, PythonGateRouteV1):
        resolved_inputs: tuple[str, ...] = ()
        resolved_argv = (sys.executable, "-B", *route.argv)
    elif isinstance(route, ToolGateRouteV1):
        resolved_inputs = tuple(
            entry.path
            for entry in candidate_manifest.entries
            if entry.blob_oid is not None and entry.path.endswith(".rs")
        )
        resolved_argv = (route.tool_id, *route.argv_prefix, *resolved_inputs)
    else:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "unsupported gate route",
        )
    active_serializer = serializer or get_local_ci_serializer()
    digest = active_serializer.resolved_invocation_digest(
        gate.gate_id, resolved_argv, resolved_inputs
    )
    return ResolvedGateInvocationV1(
        gate_id=gate.gate_id,
        resolved_argv=resolved_argv,
        resolved_inputs=resolved_inputs,
        resolved_invocation_sha256=digest,
    )


def build_gate_result(
    gate: GateSpec,
    candidate_manifest: CanonicalCandidateManifestV1,
    *,
    status: GateStatus,
    exit_code: int | None,
    duration_ms: int,
    detail: str,
) -> GateResult:
    """Bind measured details to the one pure resolution for an active gate."""
    resolved = resolve_gate_invocation(gate, candidate_manifest)
    return GateResult(
        gate_id=resolved.gate_id,
        status=status,
        resolved_argv=resolved.resolved_argv,
        resolved_inputs=resolved.resolved_inputs,
        resolved_invocation_sha256=resolved.resolved_invocation_sha256,
        exit_code=exit_code,
        duration_ms=duration_ms,
        detail=detail,
    )


def _validated_results(results: Sequence[GateResult]) -> tuple[GateResult, ...]:
    if not results:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.EMPTY_RESULTS,
            "active gate results must not be empty",
        )
    try:
        return _rehydrate_results(results)
    except LocalCiReceiptError as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.MALFORMED_RESULT,
            "one or more gate results violate the declared strict base schema",
        ) from error


def _require_gate_evaluator(
    evaluator: GateEvaluatorProtocol | None = None,
) -> GateEvaluatorProtocol:
    resolved = evaluator or get_gate_evaluator()
    if resolved is None:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.VERIFIER_ADAPTER_UNAVAILABLE,
            "no native gate evaluator is registered",
        )
    return resolved


def _gate_request(
    exact_results: tuple[GateResult, ...],
    candidate_manifest: CanonicalCandidateManifestV1,
) -> dict[str, Any]:
    return {
        "schema": _GATE_REQUEST_SCHEMA,
        "interpreter": sys.executable,
        "authority_effect": None,
        "creates_execution_authority": False,
        "manifest": candidate_manifest.model_dump(mode="json", by_alias=True),
        "catalog": [
            gate.model_dump(mode="json", by_alias=True) for gate in GATE_CATALOG_V3
        ],
        "results": [
            result.model_dump(mode="json", by_alias=True) for result in exact_results
        ],
    }


def _receipt_error_code(code: Any) -> LocalCiReceiptErrorCode:
    try:
        return LocalCiReceiptErrorCode(code)
    except ValueError:
        return LocalCiReceiptErrorCode.INVALID_RECORD


_PASS_VERDICTS: Final = frozenset(
    {LocalCiVerdict.PREFLIGHT_PASS, LocalCiVerdict.PREFLIGHT_PASS_WITH_ADVISORY_FINDINGS}
)


def _evaluation_from_receipt(receipt: Mapping[str, Any]) -> GateEvaluationV1:
    if receipt.get("status") != "PASS":
        code = _receipt_error_code(receipt.get("code"))
        detail = receipt.get("detail")
        raise LocalCiReceiptError(
            code, detail if isinstance(detail, str) else str(detail)
        )
    try:
        evaluation = GateEvaluationV1(
            verdict=LocalCiVerdict(receipt["verdict"]),
            advisory_findings=tuple(
                AdvisoryFindingV1(**finding)
                for finding in receipt["advisory_findings"]
            ),
            quarantine_residuals=tuple(
                QuarantineResidualV1(**residual)
                for residual in receipt["quarantine_residuals"]
            ),
        )
    except (KeyError, TypeError, ValueError, ValidationError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.VERIFIER_ADAPTER_UNAVAILABLE,
            "native gate receipt does not decode to a gate evaluation",
        ) from error
    if evaluation.verdict not in _PASS_VERDICTS:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.VERIFIER_ADAPTER_UNAVAILABLE,
            "native gate receipt reports PASS with a non-pass verdict",
        )
    return evaluation


def evaluate_gate_results(
    results: Sequence[GateResult],
    *,
    candidate_manifest: CanonicalCandidateManifestV1,
    evaluator: GateEvaluatorProtocol | None = None,
) -> GateEvaluationV1:
    """Evaluate one strict, ordered, complete active result sequence via GateEvaluatorProtocol."""
    if not GATE_CATALOG_V3.installed():
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "GATE_CATALOG_UNINSTALLED: install the gate catalog before evaluating results",
        )
    candidate_manifest = _rehydrate_manifest(candidate_manifest)
    exact_results = _validated_results(results)
    active_evaluator = _require_gate_evaluator(evaluator)
    receipt = active_evaluator.evaluate(
        _gate_request(exact_results, candidate_manifest)
    )
    return _evaluation_from_receipt(receipt)


def build_local_ci_receipt(
    invocation: LocalCiInvocationV1,
    *,
    observed_head_after: str,
    observed_main_after: str,
    results: Sequence[GateResult],
    serializer: LocalCiSerializerProtocol | None = None,
    evaluator: GateEvaluatorProtocol | None = None,
) -> LocalCiExecutionReceiptV3:
    """Build a receipt only after strict evaluation and no head/main drift."""
    try:
        exact_invocation = _rehydrate_invocation(invocation)
        head_after = _git_oid(observed_head_after, field="observed_head_after")
        main_after = _git_oid(observed_main_after, field="observed_main_after")
    except (
        TypeError,
        ValueError,
        ValidationError,
        LocalCiReceiptError,
    ) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "invocation or post-run observation is malformed",
        ) from error
    if head_after != exact_invocation.expected_head:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
            "observed_head_after does not equal expected_head",
        )
    if main_after != exact_invocation.expected_main:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
            "observed_main_after does not equal expected_main",
        )
    exact_results = _validated_results(results)
    active_serializer = serializer or get_local_ci_serializer()
    results_sha256 = active_serializer.canonical_gate_results_sha256(exact_results)
    evaluation = evaluate_gate_results(
        exact_results,
        candidate_manifest=exact_invocation.candidate_manifest,
        evaluator=evaluator,
    )
    return LocalCiExecutionReceiptV3(
        expected_head=exact_invocation.expected_head,
        observed_head_before=exact_invocation.observed_head_before,
        observed_head_after=head_after,
        expected_main=exact_invocation.expected_main,
        observed_main_before=exact_invocation.observed_main_before,
        observed_main_after=main_after,
        nonce=exact_invocation.nonce,
        gate_catalog_sha256=exact_invocation.gate_catalog_sha256,
        candidate_manifest=exact_invocation.candidate_manifest,
        evaluator_anchors=exact_invocation.evaluator_anchors,
        results=exact_results,
        results_sha256=results_sha256,
        quarantine_residuals=evaluation.quarantine_residuals,
        advisory_findings=evaluation.advisory_findings,
        verdict=evaluation.verdict,
    )


__all__ = [
    "_rehydrate_anchors",
    "_rehydrate_gate_spec",
    "_rehydrate_invocation",
    "_rehydrate_manifest",
    "_rehydrate_receipt",
    "_rehydrate_result",
    "_rehydrate_results",
    "_rehydrate_verification_inputs",
    "_strict_declared_rehydrate",
    "build_gate_result",
    "build_local_ci_receipt",
    "evaluate_gate_results",
    "resolve_gate_invocation",
]
