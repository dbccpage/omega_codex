"""Cohesive domain models, digests, and strict rehydrators for local_ci.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:models:v1
Scope fence: Pure domain aggregates, value objects, digests, and schema rehydrators; creates no execution authority.
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence
from typing import Any, Literal, TypeVar

from pydantic import (
    BaseModel,
    Field,
    ValidationError,
    ValidationInfo,
    field_validator,
    model_validator,
)

from anomalon.omega_engine.operations.domain.cicd.catalog import (
    _GATE_BY_ID,
    GATE_CATALOG_V3,
    active_gate_specs,
    install_gate_catalog,
    quarantined_gate_specs,
)
from anomalon.omega_engine.operations.domain.cicd.constants import (
    _CANONICAL_MODULE_NAME,
    _CATALOG_DOMAIN,
    _CONCRETE_PATH_TYPE,
    _IDENTIFIER_RE,
    _INVOCATION_SCHEMA,
    _LOWER_GIT_OID_RE,
    _LOWER_SHA256_RE,
    _MANIFEST_DOMAIN,
    _MANIFEST_SCHEMA,
    _MAX_CANONICAL_BYTES,
    _MAX_DETAIL_CHARACTERS,
    _MAX_INTEGER_LEXEME_DIGITS,
    _MAX_JSON_DEPTH,
    _MAX_JSON_NODES,
    _RECEIPT_DIGEST_PREFIX,
    _RECEIPT_SCHEMA,
    _RESOLUTION_DOMAIN,
    _RESULTS_DOMAIN,
    _SAFE_INTEGER_LIMIT,
    MAX_RECEIPT_BYTES,
)
from anomalon.omega_engine.operations.domain.cicd.errors import (
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
)
from anomalon.omega_engine.operations.domain.cicd.fields import (
    AnchorName,
    AnchorPath,
    BlobOid,
    CandidatePath,
    CanonicalText,
    Detail,
    DurationMs,
    EntrypointPath,
    ExitCode,
    GateDisposition,
    GateId,
    GateStatus,
    GitOid,
    LocalCiVerdict,
    OptionalBlobOid,
    OptionalSha256,
    RepoPath,
    RepoPathOrDot,
    ResidualCode,
    Sha256,
    TimeoutSeconds,
    ToolId,
    _argv_item,
    _AuthorityNullModel,
    _canonical_text,
    _git_oid,
    _identifier,
    _repo_path,
    _sha256,
    _sorted_unique,
    _StrictFrozenModel,
)
from anomalon.omega_engine.operations.domain.cicd.gate_spec import (
    GateRouteV1,
    GateSpec,
    PythonGateRouteV1,
    QuarantinedGateRouteV1,
    ToolGateRouteV1,
    load_gate_catalog_yaml,
    load_gate_spec_from_dict,
)

_ModelT = TypeVar("_ModelT", bound=BaseModel)


def resolved_invocation_digest(
    gate_id: str,
    resolved_argv: tuple[str, ...],
    resolved_inputs: tuple[str, ...],
) -> str:
    """Bind the exact resolved command and ordered input paths."""
    value = {
        "gate_id": gate_id,
        "resolved_argv": resolved_argv,
        "resolved_inputs": resolved_inputs,
    }
    canonical = (
        json.dumps(
            value,
            ensure_ascii=False,
            allow_nan=False,
            separators=(",", ":"),
            sort_keys=True,
        ).encode("utf-8")
        + b"\n"
    )
    return hashlib.sha256(_RESOLUTION_DOMAIN + canonical).hexdigest()


class TrustedEvaluatorAnchorV1(_StrictFrozenModel):
    """Integrity binding to a trusted evaluator module."""

    name: AnchorName
    path: AnchorPath
    blob_oid: BlobOid
    content_sha256: Sha256


EvaluatorAnchorV1 = TrustedEvaluatorAnchorV1


def _validate_anchors(
    anchors: tuple[TrustedEvaluatorAnchorV1, ...],
) -> tuple[TrustedEvaluatorAnchorV1, ...]:
    """Validate that evaluator anchors collection is non-empty, sorted, and unique."""
    if not anchors:
        raise ValueError("evaluator_anchors must not be empty")
    names = tuple(anchor.name for anchor in anchors)
    _sorted_unique(names, field="evaluator anchor names", casefold_unique=True)
    return anchors


class CandidateManifestEntryV1(_StrictFrozenModel):
    """Candidate file entry recorded in a candidate manifest."""

    path: CandidatePath
    blob_oid: OptionalBlobOid
    content_sha256: OptionalSha256

    @model_validator(mode="after")
    def _validate_presence_pair(self) -> CandidateManifestEntryV1:
        if (self.blob_oid is None) != (self.content_sha256 is None):
            raise ValueError("blob_oid and content_sha256 must both be present or null")
        return self


class CanonicalCandidateManifestV1(_AuthorityNullModel):
    """Canonical, sorted, collision-free candidate manifest."""

    schema_id: Literal["omega.local_ci.candidate_manifest.v1"] = Field(
        default=_MANIFEST_SCHEMA, alias="schema"
    )
    base_oid: GitOid
    head_oid: GitOid
    entries: tuple[CandidateManifestEntryV1, ...]

    @field_validator("entries")
    @classmethod
    def _validate_entries(
        cls, value: tuple[CandidateManifestEntryV1, ...]
    ) -> tuple[CandidateManifestEntryV1, ...]:
        paths = tuple(entry.path for entry in value)
        _sorted_unique(paths, field="candidate manifest paths", casefold_unique=True)
        return value


CandidateManifestV1 = CanonicalCandidateManifestV1


class LocalCiInvocationV1(_AuthorityNullModel):
    """Execution input specification for local CI."""

    schema_id: Literal["omega.local_ci.invocation.v1"] = Field(
        default=_INVOCATION_SCHEMA, alias="schema"
    )
    expected_head: GitOid
    observed_head_before: GitOid
    expected_main: GitOid
    observed_main_before: GitOid
    nonce: Sha256
    gate_catalog_sha256: Sha256
    candidate_manifest: CanonicalCandidateManifestV1
    evaluator_anchors: tuple[TrustedEvaluatorAnchorV1, ...]

    @field_validator("evaluator_anchors")
    @classmethod
    def _validate_evaluator_anchors(
        cls, value: tuple[TrustedEvaluatorAnchorV1, ...]
    ) -> tuple[TrustedEvaluatorAnchorV1, ...]:
        return _validate_anchors(value)


class LocalCiVerificationInputsV1(_AuthorityNullModel):
    """Independent values supplied by the host adapter during verification."""

    observed_head_before: GitOid
    observed_head_after: GitOid
    observed_main_before: GitOid
    observed_main_after: GitOid
    expected_results_sha256: Sha256
    candidate_manifest: CanonicalCandidateManifestV1
    evaluator_anchors: tuple[TrustedEvaluatorAnchorV1, ...]

    @field_validator("evaluator_anchors")
    @classmethod
    def _validate_evaluator_anchors(
        cls, value: tuple[TrustedEvaluatorAnchorV1, ...]
    ) -> tuple[TrustedEvaluatorAnchorV1, ...]:
        return _validate_anchors(value)


def _validate_resolved_items(
    value: tuple[str, ...], info: ValidationInfo
) -> tuple[str, ...]:
    if info.field_name == "resolved_argv" and not value:
        raise ValueError("resolved_argv must not be empty")
    if info.field_name == "resolved_inputs":
        return tuple(_repo_path(item, field="resolved input path") for item in value)
    return tuple(_argv_item(item, field=str(info.field_name)) for item in value)


class ResolvedGateInvocationV1(_AuthorityNullModel):
    """Deterministically resolved gate execution command and input arguments."""

    gate_id: GateId
    resolved_argv: tuple[str, ...]
    resolved_inputs: tuple[str, ...]
    resolved_invocation_sha256: Sha256

    @field_validator("resolved_argv", "resolved_inputs")
    @classmethod
    def _validate_items(
        cls, value: tuple[str, ...], info: ValidationInfo
    ) -> tuple[str, ...]:
        return _validate_resolved_items(value, info)

    @model_validator(mode="after")
    def _verify_digest(self, info: ValidationInfo) -> ResolvedGateInvocationV1:
        context = info.context
        expected_override = (
            context.get("expected_digest") if isinstance(context, Mapping) else None
        )
        expected = (
            expected_override
            if isinstance(expected_override, str)
            else resolved_invocation_digest(
                self.gate_id,
                self.resolved_argv,
                self.resolved_inputs,
            )
        )
        if self.resolved_invocation_sha256 != expected:
            raise ValueError("resolved invocation digest does not match its tuples")
        return self


class GateResult(_AuthorityNullModel):
    """Measured execution result of an individual gate run."""

    gate_id: GateId
    status: GateStatus
    resolved_argv: tuple[str, ...]
    resolved_inputs: tuple[str, ...]
    resolved_invocation_sha256: Sha256
    exit_code: ExitCode
    duration_ms: DurationMs
    detail: Detail

    @field_validator("resolved_argv", "resolved_inputs")
    @classmethod
    def _validate_items(
        cls, value: tuple[str, ...], info: ValidationInfo
    ) -> tuple[str, ...]:
        return _validate_resolved_items(value, info)

    @model_validator(mode="after")
    def _validate_result(self) -> GateResult:
        expected = resolved_invocation_digest(
            self.gate_id,
            self.resolved_argv,
            self.resolved_inputs,
        )
        if self.resolved_invocation_sha256 != expected:
            raise ValueError("resolved invocation digest does not match its tuples")
        if self.status in {GateStatus.PASS, GateStatus.FAIL}:
            if self.exit_code is None:
                raise ValueError("PASS and FAIL require an exit_code")
            if self.status is GateStatus.PASS and self.exit_code != 0:
                raise ValueError("PASS requires exit_code zero")
            if self.status is GateStatus.FAIL and self.exit_code == 0:
                raise ValueError("FAIL requires a nonzero exit_code")
        elif self.exit_code is not None:
            raise ValueError("non-exit statuses require a null exit_code")
        return self


class QuarantineResidualV1(_StrictFrozenModel):
    """Audit residual for a quarantined gate."""

    gate_id: GateId
    residual_code: ResidualCode
    legacy_route: CanonicalText
    reason: CanonicalText


class AdvisoryFindingV1(_StrictFrozenModel):
    """Non-blocking finding from an advisory gate run."""

    gate_id: GateId
    status: Literal["FAIL", "TIMEOUT", "UNAVAILABLE"]
    detail: Detail


class GateEvaluationV1(_AuthorityNullModel):
    """Pure evaluation of gate results against required and advisory policies."""

    verdict: LocalCiVerdict
    advisory_findings: tuple[AdvisoryFindingV1, ...]
    quarantine_residuals: tuple[QuarantineResidualV1, ...]


class LocalCiExecutionReceiptV3(_AuthorityNullModel):
    """Immutable, authority-null execution receipt for a completed local-CI run."""

    schema_id: Literal["omega.local_ci.execution_receipt.v3"] = Field(
        default=_RECEIPT_SCHEMA, alias="schema"
    )
    expected_head: GitOid
    observed_head_before: GitOid
    observed_head_after: GitOid
    expected_main: GitOid
    observed_main_before: GitOid
    observed_main_after: GitOid
    nonce: Sha256
    gate_catalog_sha256: Sha256
    candidate_manifest: CanonicalCandidateManifestV1
    evaluator_anchors: tuple[TrustedEvaluatorAnchorV1, ...]
    results: tuple[GateResult, ...]
    results_sha256: Sha256
    quarantine_residuals: tuple[QuarantineResidualV1, ...]
    advisory_findings: tuple[AdvisoryFindingV1, ...]
    verdict: LocalCiVerdict

    @field_validator("evaluator_anchors")
    @classmethod
    def _validate_evaluator_anchors(
        cls, value: tuple[TrustedEvaluatorAnchorV1, ...]
    ) -> tuple[TrustedEvaluatorAnchorV1, ...]:
        return _validate_anchors(value)


def _strict_declared_rehydrate(
    value: Any, model_type: type[_ModelT], *, label: str
) -> _ModelT:
    """Rebuild an exact base model from its declared serializer's primitives."""
    if type(value) is not model_type:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            f"{label} must be an exact {model_type.__name__}",
        )
    try:
        primitive = model_type.__pydantic_serializer__.to_python(
            value,
            mode="python",
            by_alias=True,
            warnings="error",
        )
        rebuilt = model_type.model_validate(primitive, strict=True)
    except (
        ValidationError,
        ValueError,
        TypeError,
        AttributeError,
        RuntimeError,
        LookupError,
    ) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            f"{label} does not satisfy its declared strict base schema",
        ) from error
    if type(rebuilt) is not model_type:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            f"{label} did not rehydrate as its declared base type",
        )
    return rebuilt


def _require_exact_tuple(
    value: Any, item_type: type[Any], *, label: str
) -> None:
    if type(value) is not tuple or any(  # noqa: E721
        type(item) is not item_type for item in value  # noqa: E721
    ):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            f"{label} must be a tuple of exact {item_type.__name__} values",
        )


def _required_model_field(value: BaseModel, field: str, *, label: str) -> Any:
    try:
        return object.__getattribute__(value, field)
    except (AttributeError, RuntimeError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            f"{label} is missing required field {field!r}",
        ) from error


def _rehydrate_manifest(value: Any) -> CanonicalCandidateManifestV1:
    if type(value) is not CanonicalCandidateManifestV1:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "candidate manifest must be an exact CanonicalCandidateManifestV1",
        )
    _require_exact_tuple(
        _required_model_field(value, "entries", label="candidate manifest"),
        CandidateManifestEntryV1,
        label="candidate manifest entries",
    )
    rebuilt = _strict_declared_rehydrate(
        value, CanonicalCandidateManifestV1, label="candidate manifest"
    )
    _require_exact_tuple(
        rebuilt.entries,
        CandidateManifestEntryV1,
        label="rehydrated candidate manifest entries",
    )
    return rebuilt


def _rehydrate_anchors(
    value: Any, *, label: str
) -> tuple[TrustedEvaluatorAnchorV1, ...]:
    _require_exact_tuple(value, TrustedEvaluatorAnchorV1, label=label)
    return tuple(
        _strict_declared_rehydrate(
            anchor, TrustedEvaluatorAnchorV1, label=f"{label} item"
        )
        for anchor in value
    )


_EXPECTED_ROUTE_TYPES: dict[str, type[Any]] = {
    "PYTHON": PythonGateRouteV1,
    "TOOL": ToolGateRouteV1,
    "QUARANTINED": QuarantinedGateRouteV1,
}


def _rehydrate_gate_spec(value: Any) -> GateSpec:
    if type(value) is not GateSpec:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "gate must be an exact GateSpec",
        )
    route = _required_model_field(value, "route", label="gate spec")
    if type(route) not in {  # noqa: E721
        PythonGateRouteV1,
        ToolGateRouteV1,
        QuarantinedGateRouteV1,
    }:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "gate route must be an exact declared route base type",
        )
    runner_kind = _required_model_field(route, "runner_kind", label="gate route")
    expected_route_type = (
        _EXPECTED_ROUTE_TYPES.get(runner_kind)
        if isinstance(runner_kind, str)
        else None
    )
    if expected_route_type is None:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "gate route has an unknown discriminator",
        )
    if type(route) is not expected_route_type:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "gate route must be the exact declared route base type",
        )
    rebuilt = _strict_declared_rehydrate(value, GateSpec, label="gate spec")
    canonical = _GATE_BY_ID.get(rebuilt.gate_id)
    if canonical is None or rebuilt != canonical:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.RESULT_BINDING_MISMATCH,
            "gate spec is not the exact canonical catalog entry",
        )
    return canonical


def _rehydrate_result(value: Any) -> GateResult:
    return _strict_declared_rehydrate(value, GateResult, label="gate result")


def _rehydrate_results(values: Any) -> tuple[GateResult, ...]:
    if isinstance(values, (str, bytes)) or not isinstance(values, Sequence):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.MALFORMED_RESULT,
            "gate results must be an ordered sequence",
        )
    return tuple(_rehydrate_result(value) for value in values)


def _rehydrate_invocation(value: Any) -> LocalCiInvocationV1:
    if type(value) is not LocalCiInvocationV1:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "invocation must be an exact LocalCiInvocationV1",
        )
    _rehydrate_manifest(
        _required_model_field(value, "candidate_manifest", label="invocation")
    )
    _rehydrate_anchors(
        _required_model_field(value, "evaluator_anchors", label="invocation"),
        label="invocation evaluator anchors",
    )
    rebuilt = _strict_declared_rehydrate(
        value, LocalCiInvocationV1, label="local-CI invocation"
    )
    _rehydrate_manifest(rebuilt.candidate_manifest)
    _rehydrate_anchors(
        rebuilt.evaluator_anchors,
        label="rehydrated invocation evaluator anchors",
    )
    return rebuilt


def _rehydrate_verification_inputs(value: Any) -> LocalCiVerificationInputsV1:
    if type(value) is not LocalCiVerificationInputsV1:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "verification inputs must be exact LocalCiVerificationInputsV1",
        )
    _rehydrate_manifest(
        _required_model_field(
            value, "candidate_manifest", label="verification inputs"
        )
    )
    _rehydrate_anchors(
        _required_model_field(
            value, "evaluator_anchors", label="verification inputs"
        ),
        label="verification input evaluator anchors",
    )
    rebuilt = _strict_declared_rehydrate(
        value, LocalCiVerificationInputsV1, label="verification inputs"
    )
    _rehydrate_manifest(rebuilt.candidate_manifest)
    _rehydrate_anchors(
        rebuilt.evaluator_anchors,
        label="rehydrated verification input evaluator anchors",
    )
    return rebuilt


def _validate_receipt_tuples(
    results: Any,
    residuals: Any,
    findings: Any,
    *,
    prefix: str = "",
) -> None:
    lead = f"{prefix} " if prefix else ""
    _require_exact_tuple(results, GateResult, label=f"{lead}receipt results")
    _require_exact_tuple(
        residuals,
        QuarantineResidualV1,
        label=f"{lead}receipt quarantine residuals",
    )
    _require_exact_tuple(
        findings,
        AdvisoryFindingV1,
        label=f"{lead}receipt advisory findings",
    )


def _rehydrate_receipt(value: Any) -> LocalCiExecutionReceiptV3:
    if type(value) is not LocalCiExecutionReceiptV3:  # noqa: E721
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "receipt must be an exact LocalCiExecutionReceiptV3",
        )
    _rehydrate_manifest(
        _required_model_field(value, "candidate_manifest", label="receipt")
    )
    _rehydrate_anchors(
        _required_model_field(value, "evaluator_anchors", label="receipt"),
        label="receipt evaluator anchors",
    )
    results = _required_model_field(value, "results", label="receipt")
    residuals = _required_model_field(value, "quarantine_residuals", label="receipt")
    findings = _required_model_field(value, "advisory_findings", label="receipt")
    _validate_receipt_tuples(results, residuals, findings)
    for result in results:
        _rehydrate_result(result)
    rebuilt = _strict_declared_rehydrate(
        value, LocalCiExecutionReceiptV3, label="local-CI receipt"
    )
    _rehydrate_manifest(rebuilt.candidate_manifest)
    _rehydrate_anchors(
        rebuilt.evaluator_anchors, label="rehydrated receipt evaluator anchors"
    )
    _validate_receipt_tuples(
        rebuilt.results,
        rebuilt.quarantine_residuals,
        rebuilt.advisory_findings,
        prefix="rehydrated",
    )
    return rebuilt


__all__ = (
    "AdvisoryFindingV1",
    "AnchorName",
    "AnchorPath",
    "BlobOid",
    "CandidateManifestEntryV1",
    "CandidateManifestV1",
    "CandidatePath",
    "CanonicalCandidateManifestV1",
    "CanonicalText",
    "Detail",
    "DurationMs",
    "EntrypointPath",
    "EvaluatorAnchorV1",
    "ExitCode",
    "GATE_CATALOG_V3",
    "GateDisposition",
    "GateEvaluationV1",
    "GateId",
    "GateResult",
    "GateRouteV1",
    "GateSpec",
    "GateStatus",
    "GitOid",
    "LocalCiExecutionReceiptV3",
    "LocalCiInvocationV1",
    "LocalCiReceiptError",
    "LocalCiReceiptErrorCode",
    "LocalCiVerdict",
    "LocalCiVerificationInputsV1",
    "MAX_RECEIPT_BYTES",
    "OptionalBlobOid",
    "OptionalSha256",
    "PythonGateRouteV1",
    "QuarantineResidualV1",
    "QuarantinedGateRouteV1",
    "RepoPath",
    "RepoPathOrDot",
    "ResidualCode",
    "ResolvedGateInvocationV1",
    "Sha256",
    "TimeoutSeconds",
    "ToolGateRouteV1",
    "ToolId",
    "TrustedEvaluatorAnchorV1",
    "_AuthorityNullModel",
    "_CANONICAL_MODULE_NAME",
    "_CATALOG_DOMAIN",
    "_CONCRETE_PATH_TYPE",
    "_GATE_BY_ID",
    "_IDENTIFIER_RE",
    "_INVOCATION_SCHEMA",
    "_LOWER_GIT_OID_RE",
    "_LOWER_SHA256_RE",
    "_MANIFEST_DOMAIN",
    "_MANIFEST_SCHEMA",
    "_MAX_CANONICAL_BYTES",
    "_MAX_DETAIL_CHARACTERS",
    "_MAX_INTEGER_LEXEME_DIGITS",
    "_MAX_JSON_DEPTH",
    "_MAX_JSON_NODES",
    "_RECEIPT_DIGEST_PREFIX",
    "_RECEIPT_SCHEMA",
    "_RESOLUTION_DOMAIN",
    "_RESULTS_DOMAIN",
    "_SAFE_INTEGER_LIMIT",
    "_StrictFrozenModel",
    "_argv_item",
    "_canonical_text",
    "_git_oid",
    "_identifier",
    "_rehydrate_anchors",
    "_rehydrate_gate_spec",
    "_rehydrate_invocation",
    "_rehydrate_manifest",
    "_rehydrate_receipt",
    "_rehydrate_result",
    "_rehydrate_results",
    "_rehydrate_verification_inputs",
    "_repo_path",
    "_require_exact_tuple",
    "_required_model_field",
    "_sha256",
    "_sorted_unique",
    "_strict_declared_rehydrate",
    "_validate_anchors",
    "active_gate_specs",
    "install_gate_catalog",
    "load_gate_catalog_yaml",
    "load_gate_spec_from_dict",
    "quarantined_gate_specs",
    "resolved_invocation_digest",
)
