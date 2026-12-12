from __future__ import annotations
import json
from dataclasses import dataclass
from typing import Any, Mapping, cast
from .canonical import canonical_id
from .constants import AUTHORITY_EFFECT_NONE, DIGEST_PATTERN, IDENTIFIER_PATTERN
from .anti_skill_v2_support import (
    ACTIVATION_PROFILE_SCHEMA_V1,
    CASE_RESULT_SCHEMA_V1,
    CLAIM_MODES,
    COLLECTION_FIELDS,
    EVALUATION_RECEIPT_SCHEMA_V2,
    FIXTURE_BANK_SCHEMA_V1,
    FIXTURE_CASE_SCHEMA_V1,
    HIT_DISPOSITIONS,
    HIT_SCHEMA_V1,
    HUMAN_DECISION_SCHEMA_V1,
    MAX_ANTI_SKILL_ITEMS,
    MAX_ANTI_SKILL_TEXT_BYTES,
    MAX_PREDICATE_ATOMS,
    PREDICATE_ATOM_SCHEMA_V1,
    PREDICATE_EXPRESSION_SCHEMA_V1,
    PREDICATE_MODES,
    PREDICATE_OPERATORS,
    REQUESTED_EFFECTS,
    SCALAR_FIELDS,
    SPEC_SCHEMA_V2,
    SUBJECT_FIELDS,
    SUBJECT_SCHEMA_V1,
    VERIFIED_REGISTRY_SCHEMA_V1,
    _digest,
    _exact_bool,
    _exact_object,
    _identifier,
    _semantic_id,
    _string_tuple,
    _text,
    _wire_tuple,
    canonical_json_bytes,
)


@dataclass(frozen=True, slots=True)
class AntiSkillSubjectV1:
    claim_scope: tuple[str, ...]
    evidence_scope: tuple[str, ...]
    producer_identity: str
    verifier_identity: str
    claim_mode: str
    requested_effect: str
    approval_reference: str = ""
    nonclaims: tuple[str, ...] = ()
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = SUBJECT_SCHEMA_V1
    subject_id: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(
            self, "claim_scope", _string_tuple(self.claim_scope, "claim_scope", identifiers=True)
        )
        object.__setattr__(
            self,
            "evidence_scope",
            _string_tuple(self.evidence_scope, "evidence_scope", identifiers=True),
        )
        if not self.claim_scope:
            raise ValueError("claim_scope must not be empty")
        _identifier(self.producer_identity, "producer_identity")
        _identifier(self.verifier_identity, "verifier_identity")
        if self.claim_mode not in CLAIM_MODES:
            raise ValueError("claim_mode is not closed")
        if self.requested_effect not in REQUESTED_EFFECTS:
            raise ValueError("requested_effect is not closed")
        if self.approval_reference:
            _digest(self.approval_reference, "approval_reference")
        object.__setattr__(self, "nonclaims", _string_tuple(self.nonclaims, "nonclaims"))
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("anti-skill subject authority_effect must be None")
        if self.schema_version != SUBJECT_SCHEMA_V1:
            raise ValueError("unsupported anti-skill subject schema")
        expected = _semantic_id(SUBJECT_SCHEMA_V1, self._payload())
        if self.subject_id and self.subject_id != expected:
            raise ValueError("subject_id does not match canonical content")
        object.__setattr__(self, "subject_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "claim_scope": list(self.claim_scope),
            "evidence_scope": list(self.evidence_scope),
            "producer_identity": self.producer_identity,
            "verifier_identity": self.verifier_identity,
            "claim_mode": self.claim_mode,
            "requested_effect": self.requested_effect,
            "approval_reference": self.approval_reference,
            "nonclaims": list(self.nonclaims),
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "subject_id": self.subject_id}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillSubjectV1":
        wire = _exact_object(
            value,
            frozenset(
                {
                    "claim_scope",
                    "evidence_scope",
                    "producer_identity",
                    "verifier_identity",
                    "claim_mode",
                    "requested_effect",
                    "approval_reference",
                    "nonclaims",
                    "authority_effect",
                    "schema_version",
                    "subject_id",
                }
            ),
            "anti-skill subject",
        )
        return cls(
            claim_scope=_wire_tuple(wire["claim_scope"], "claim_scope", identifiers=True),
            evidence_scope=_wire_tuple(wire["evidence_scope"], "evidence_scope", identifiers=True),
            producer_identity=_identifier(wire["producer_identity"], "producer_identity"),
            verifier_identity=_identifier(wire["verifier_identity"], "verifier_identity"),
            claim_mode=_text(wire["claim_mode"], "claim_mode"),
            requested_effect=_text(wire["requested_effect"], "requested_effect"),
            approval_reference=_text(
                wire["approval_reference"], "approval_reference", allow_empty=True
            ),
            nonclaims=_wire_tuple(wire["nonclaims"], "nonclaims"),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            subject_id=_digest(wire["subject_id"], "subject_id"),
        )
