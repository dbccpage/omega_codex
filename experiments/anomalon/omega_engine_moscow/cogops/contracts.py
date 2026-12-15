"""Tier 2 Cognitive Operations (cog_ops) boundary contracts and Woland dispatch.

AuthorityEffect: None.
GenesisEffect: None.
Terms: Holds only on declared inspection terms of experiments/anomalon/cog_ops/DESIGN.md
and experiments/anomalon/woland/DESIGN.md (OPP-10, OPP-11, RQ-COG-01, RQ-COG-02).
"""

from __future__ import annotations

import re
from fractions import Fraction
from typing import Any, Literal

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictInt,
    StrictStr,
    field_validator,
    model_validator,
)

ALLOWED_CARRIER_CONTEXT_KEYS: frozenset[str] = frozenset(
    {
        "subject_path",
        "subject_kind",
        "bout_id",
        "findings",
        "antibodies",
        "evidence_receipt",
    }
)

_IDENTIFIER_RE = re.compile(r"^[A-Za-z0-9._:/@-]+\Z")
_ALLOWED_BASELINE_ID = "direct_with_public_checks"


def _require_non_empty_stripped(value: str, field_name: str) -> str:
    if not value or value.strip() != value:
        raise ValueError(f"{field_name} must be a non-empty normalized string")
    return value


class CogOpsFindingV1(BaseModel):
    """Typed diagnostic finding produced by a deterministic cog_ops probe."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    probe_id: StrictStr
    code: StrictStr
    path: StrictStr
    line: StrictInt = Field(ge=0)

    @field_validator("probe_id", "code", "path")
    @classmethod
    def _validate_non_empty(cls, value: str, info: Any) -> str:
        return _require_non_empty_stripped(value, info.field_name)


class CogOpsAntibodyV1(BaseModel):
    """Typed candidate antibody diagnostic record (AuthorityEffect: None)."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    probe_id: StrictStr
    code: StrictStr
    repair_class: StrictStr
    path: StrictStr
    line: StrictInt = Field(ge=0)
    authority_effect: Literal["None"] = "None"

    @field_validator("probe_id", "code", "repair_class", "path")
    @classmethod
    def _validate_non_empty(cls, value: str, info: Any) -> str:
        return _require_non_empty_stripped(value, info.field_name)


class CogOpsProbeEnvelopeV1(BaseModel):
    """Strict input envelope for cog_ops static probe outputs entering Woland."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    subject_path: StrictStr
    subject_kind: StrictStr
    bout_id: StrictStr
    findings: list[CogOpsFindingV1]
    antibodies: list[CogOpsAntibodyV1]
    evidence_receipt: StrictStr
    terms_ref: StrictStr
    authority_effect: Literal["None"] = "None"

    @field_validator(
        "subject_path",
        "subject_kind",
        "bout_id",
        "evidence_receipt",
        "terms_ref",
    )
    @classmethod
    def _validate_non_empty(cls, value: str, info: Any) -> str:
        return _require_non_empty_stripped(value, info.field_name)


class WolandBoutPayloadV1(BaseModel):
    """Allowlist-filtered WolandBoutRequestV1-compatible payload (OPP-11)."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    schema_version: Literal["omega.woland.bout-request.v1"] = (
        "omega.woland.bout-request.v1"
    )
    objective: StrictStr
    task_key: StrictStr
    carrier_context: dict[str, Any]
    fixture_mode: Literal[True] = True
    max_rounds: StrictInt = Field(default=4, ge=1, le=10)
    authority_effect: Literal["None"] = "None"
    terms_ref: StrictStr

    @field_validator("objective", "terms_ref")
    @classmethod
    def _validate_non_empty(cls, value: str, info: Any) -> str:
        return _require_non_empty_stripped(value, info.field_name)

    @field_validator("task_key")
    @classmethod
    def _validate_task_key(cls, value: str) -> str:
        _require_non_empty_stripped(value, "task_key")
        if _IDENTIFIER_RE.fullmatch(value) is None:
            raise ValueError(
                "task_key must contain only ASCII letters, digits, and ._:/@-"
            )
        return value

    @field_validator("carrier_context")
    @classmethod
    def _validate_carrier_context_allowlist(
        cls, value: dict[str, Any]
    ) -> dict[str, Any]:
        keys = set(value.keys())
        unexpected = sorted(keys - ALLOWED_CARRIER_CONTEXT_KEYS)
        if unexpected:
            raise ValueError(
                f"carrier_context contains unlisted keys: {unexpected}"
            )
        missing = sorted(ALLOWED_CARRIER_CONTEXT_KEYS - keys)
        if missing:
            raise ValueError(
                f"carrier_context is missing required allowlist keys: {missing}"
            )
        for text_key in ("subject_path", "subject_kind", "bout_id", "evidence_receipt"):
            item = value[text_key]
            if type(item) is not str:
                raise TypeError(f"carrier_context[{text_key!r}] must be str")
            _require_non_empty_stripped(item, f"carrier_context[{text_key!r}]")
        findings_raw = value["findings"]
        antibodies_raw = value["antibodies"]
        if type(findings_raw) is not list:
            raise TypeError("carrier_context['findings'] must be a list")
        if type(antibodies_raw) is not list:
            raise TypeError("carrier_context['antibodies'] must be a list")
        validated_findings = [
            CogOpsFindingV1.model_validate(item).model_dump()
            for item in findings_raw
        ]
        validated_antibodies = [
            CogOpsAntibodyV1.model_validate(item).model_dump()
            for item in antibodies_raw
        ]
        return {
            "subject_path": value["subject_path"],
            "subject_kind": value["subject_kind"],
            "bout_id": value["bout_id"],
            "findings": validated_findings,
            "antibodies": validated_antibodies,
            "evidence_receipt": value["evidence_receipt"],
        }


class CogOpsRefusalV1(BaseModel):
    """Typed fail-closed refusal emitted by cog_ops boundary operations."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    code: Literal[
        "EXECUTION_UNAVAILABLE",
        "TIER2_QUARANTINED",
        "UNBOUND_EXPLOIT",
        "INVALID_BINDING",
    ]
    detail: StrictStr
    terms_ref: StrictStr
    authority_effect: Literal["None"] = "None"
    is_err: Literal[True] = True

    @field_validator("detail", "terms_ref")
    @classmethod
    def _validate_non_empty(cls, value: str, info: Any) -> str:
        return _require_non_empty_stripped(value, info.field_name)


class CogOpsDispatchReceiptV1(BaseModel):
    """Typed dispatch receipt when a Woland service accepts and returns a run ID."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    status: Literal["DISPATCHED"] = "DISPATCHED"
    receipt_id: StrictStr
    task_key: StrictStr
    bout_id: StrictStr
    terms_ref: StrictStr
    fixture_mode: Literal[True] = True
    authority_effect: Literal["None"] = "None"
    is_err: Literal[False] = False

    @field_validator("receipt_id", "task_key", "bout_id", "terms_ref")
    @classmethod
    def _validate_non_empty(cls, value: str, info: Any) -> str:
        return _require_non_empty_stripped(value, info.field_name)


def _derive_task_key(bout_id: str) -> str:
    sanitized = re.sub(r"[^A-Za-z0-9._:/@-]+", "_", bout_id)
    return f"cog_ops:{sanitized}"


def to_woland_bout_payload(
    envelope: CogOpsProbeEnvelopeV1,
    *,
    objective: str | None = None,
    task_key: str | None = None,
    max_rounds: int = 4,
) -> WolandBoutPayloadV1:
    """Project an allowlist-filtered WolandBoutRequestV1-compatible payload.

    Only the six allowlisted diagnostic keys enter carrier_context, with
    fixture_mode=True and authority_effect='None'.
    """
    if not isinstance(envelope, CogOpsProbeEnvelopeV1):
        raise TypeError("envelope must be a CogOpsProbeEnvelopeV1 instance")
    resolved_objective = (
        objective
        if objective is not None
        else f"Examine {envelope.subject_path} under Woland retinue."
    )
    resolved_task_key = (
        task_key if task_key is not None else _derive_task_key(envelope.bout_id)
    )
    carrier_context = {
        "subject_path": envelope.subject_path,
        "subject_kind": envelope.subject_kind,
        "bout_id": envelope.bout_id,
        "findings": [item.model_dump() for item in envelope.findings],
        "antibodies": [item.model_dump() for item in envelope.antibodies],
        "evidence_receipt": envelope.evidence_receipt,
    }
    return WolandBoutPayloadV1(
        objective=resolved_objective,
        task_key=resolved_task_key,
        carrier_context=carrier_context,
        fixture_mode=True,
        max_rounds=max_rounds,
        authority_effect="None",
        terms_ref=envelope.terms_ref,
    )


def _outcome_is_error(outcome: Any) -> bool:
    flag = getattr(outcome, "is_err", False)
    if callable(flag):
        return bool(flag())
    return bool(flag)


def _extract_error_detail(outcome: Any) -> str:
    unwrap_err = getattr(outcome, "unwrap_err", None)
    if callable(unwrap_err):
        err = unwrap_err()
        code = getattr(err, "code", None)
        message = getattr(err, "message", getattr(err, "detail", None))
        if code is not None and message is not None:
            return f"woland refused: {code}: {message}"
        return f"woland refused: {err}"
    return "woland refused without detail"


def _extract_receipt_id(outcome: Any) -> str | None:
    unwrap = getattr(outcome, "unwrap", None)
    result = unwrap() if callable(unwrap) else outcome
    if isinstance(result, dict):
        receipt_id = result.get("receipt_id")
    else:
        receipt_id = getattr(result, "receipt_id", None)
    if type(receipt_id) is str and receipt_id.strip() == receipt_id and receipt_id:
        return receipt_id
    return None


def dispatch_to_woland(
    envelope: CogOpsProbeEnvelopeV1,
    woland_service: Any,
    *,
    objective: str | None = None,
    task_key: str | None = None,
    max_rounds: int = 4,
) -> CogOpsDispatchReceiptV1 | CogOpsRefusalV1:
    """Dispatch an allowlist-filtered payload to Woland, failing closed if absent."""
    payload = to_woland_bout_payload(
        envelope,
        objective=objective,
        task_key=task_key,
        max_rounds=max_rounds,
    )
    if woland_service is None:
        return CogOpsRefusalV1(
            code="EXECUTION_UNAVAILABLE",
            detail="woland_service is None",
            terms_ref=envelope.terms_ref,
            authority_effect="None",
        )
    execute_bout = getattr(woland_service, "execute_bout", None)
    if not callable(execute_bout):
        return CogOpsRefusalV1(
            code="EXECUTION_UNAVAILABLE",
            detail="woland_service lacks callable execute_bout",
            terms_ref=envelope.terms_ref,
            authority_effect="None",
        )
    try:
        outcome = execute_bout(payload)
    except Exception as exc:
        return CogOpsRefusalV1(
            code="EXECUTION_UNAVAILABLE",
            detail=f"{type(exc).__name__}: {exc}",
            terms_ref=envelope.terms_ref,
            authority_effect="None",
        )
    if _outcome_is_error(outcome):
        return CogOpsRefusalV1(
            code="EXECUTION_UNAVAILABLE",
            detail=_extract_error_detail(outcome),
            terms_ref=envelope.terms_ref,
            authority_effect="None",
        )
    receipt_id = _extract_receipt_id(outcome)
    if receipt_id is None:
        return CogOpsRefusalV1(
            code="EXECUTION_UNAVAILABLE",
            detail="woland outcome missing valid receipt_id",
            terms_ref=envelope.terms_ref,
            authority_effect="None",
        )
    return CogOpsDispatchReceiptV1(
        receipt_id=receipt_id,
        task_key=payload.task_key,
        bout_id=envelope.bout_id,
        terms_ref=envelope.terms_ref,
        fixture_mode=True,
        authority_effect="None",
    )


class ExploitCountermeasurePairV1(BaseModel):
    """Single 1-to-1 exploit-to-countermeasure UID pair (PFP-IG-09)."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    exploit_uid: StrictStr
    countermeasure_uid: StrictStr

    @field_validator("exploit_uid", "countermeasure_uid")
    @classmethod
    def _validate_non_empty(cls, value: str, info: Any) -> str:
        return _require_non_empty_stripped(value, info.field_name)


class CountermeasureUidBindingV1(BaseModel):
    """1-to-1 non-dangling exploit-to-countermeasure UID binding table (PFP-IG-09, RQ-COG-02)."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    bindings: list[ExploitCountermeasurePairV1]
    known_exploit_uids: frozenset[StrictStr]
    known_countermeasure_uids: frozenset[StrictStr]
    detected_exploit_uids: list[StrictStr] = Field(default_factory=list)
    terms_ref: StrictStr
    authority_effect: Literal["None"] = "None"

    @field_validator("terms_ref")
    @classmethod
    def _validate_terms_ref(cls, value: str) -> str:
        return _require_non_empty_stripped(value, "terms_ref")

    @field_validator("known_exploit_uids", "known_countermeasure_uids")
    @classmethod
    def _validate_known_uids(
        cls, value: frozenset[str], info: Any
    ) -> frozenset[str]:
        for uid in value:
            _require_non_empty_stripped(uid, info.field_name)
        return value

    @field_validator("detected_exploit_uids")
    @classmethod
    def _validate_detected_uids(cls, value: list[str]) -> list[str]:
        for uid in value:
            _require_non_empty_stripped(uid, "detected_exploit_uids")
        return value

    @model_validator(mode="after")
    def _validate_bijection_and_non_dangling(self) -> "CountermeasureUidBindingV1":
        seen_exploits: set[str] = set()
        seen_countermeasures: set[str] = set()
        for pair in self.bindings:
            if pair.exploit_uid not in self.known_exploit_uids:
                raise ValueError(
                    f"dangling exploit_uid {pair.exploit_uid!r} not in known_exploit_uids"
                )
            if pair.countermeasure_uid not in self.known_countermeasure_uids:
                raise ValueError(
                    f"dangling countermeasure_uid {pair.countermeasure_uid!r} "
                    "not in known_countermeasure_uids"
                )
            if pair.exploit_uid in seen_exploits:
                raise ValueError(
                    f"duplicate exploit_uid {pair.exploit_uid!r} in bindings"
                )
            if pair.countermeasure_uid in seen_countermeasures:
                raise ValueError(
                    f"duplicate countermeasure_uid {pair.countermeasure_uid!r} "
                    "in bindings (must be 1-to-1)"
                )
            seen_exploits.add(pair.exploit_uid)
            seen_countermeasures.add(pair.countermeasure_uid)

        seen_detected: set[str] = set()
        for exploit_uid in self.detected_exploit_uids:
            if exploit_uid in seen_detected:
                raise ValueError(
                    f"duplicate detected_exploit_uid {exploit_uid!r}"
                )
            seen_detected.add(exploit_uid)
            if exploit_uid not in self.known_exploit_uids:
                raise ValueError(
                    f"dangling detected exploit_uid {exploit_uid!r}"
                )
            if exploit_uid not in seen_exploits:
                raise ValueError(
                    f"unbound detected exploit_uid {exploit_uid!r} lacks countermeasure"
                )
        return self


class Tier2GraduationCandidateV1(BaseModel):
    """Non-authoritative evaluation record when a Tier 2 delta exceeds zero."""

    model_config = ConfigDict(extra="forbid", frozen=True)

    status: Literal["ELIGIBLE_FOR_HUMAN_REVIEW"] = "ELIGIBLE_FOR_HUMAN_REVIEW"
    baseline_id: Literal["direct_with_public_checks"] = "direct_with_public_checks"
    matched_spend_delta_exact: StrictStr
    terms_ref: StrictStr
    authority_effect: Literal["None"] = "None"
    is_err: Literal[False] = False


def evaluate_tier2_graduation(
    matched_spend_delta: Fraction,
    baseline_id: str,
    terms_ref: str,
) -> Tier2GraduationCandidateV1 | CogOpsRefusalV1:
    """Enforce Tier 2 quarantine gate against WF53 / R2-R4 null-delta controls."""
    _require_non_empty_stripped(terms_ref, "terms_ref")
    if type(matched_spend_delta) is not Fraction:
        raise TypeError("matched_spend_delta must be an exact Fraction")
    if baseline_id != _ALLOWED_BASELINE_ID:
        return CogOpsRefusalV1(
            code="TIER2_QUARANTINED",
            detail=(
                f"baseline_id {baseline_id!r} does not match {_ALLOWED_BASELINE_ID!r}"
            ),
            terms_ref=terms_ref,
            authority_effect="None",
        )
    if matched_spend_delta <= Fraction(0):
        return CogOpsRefusalV1(
            code="TIER2_QUARANTINED",
            detail=(
                f"matched_spend_delta {matched_spend_delta} <= 0 against "
                f"{_ALLOWED_BASELINE_ID}"
            ),
            terms_ref=terms_ref,
            authority_effect="None",
        )
    return Tier2GraduationCandidateV1(
        matched_spend_delta_exact=str(matched_spend_delta),
        terms_ref=terms_ref,
        authority_effect="None",
    )
