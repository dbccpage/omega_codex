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
class AntiSkillCaseResultV1:
    case_id: str
    case_digest: str
    expected_hit: bool
    observed_hit: bool
    negative_control: bool
    passed: bool
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = CASE_RESULT_SCHEMA_V1
    result_id: str = ""

    def __post_init__(self) -> None:
        _identifier(self.case_id, "case_id")
        _digest(self.case_digest, "case_digest")
        for field in ("expected_hit", "observed_hit", "negative_control", "passed"):
            _exact_bool(getattr(self, field), field)
        computed = self.expected_hit == self.observed_hit
        if self.negative_control:
            computed = computed and (not self.observed_hit)
        if self.passed != computed:
            raise ValueError("case result passed is not independently derived")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("case result authority_effect must be None")
        if self.schema_version != CASE_RESULT_SCHEMA_V1:
            raise ValueError("unsupported case result schema")
        expected = _semantic_id(CASE_RESULT_SCHEMA_V1, self._payload())
        if self.result_id and self.result_id != expected:
            raise ValueError("result_id does not match canonical content")
        object.__setattr__(self, "result_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "case_id": self.case_id,
            "case_digest": self.case_digest,
            "expected_hit": self.expected_hit,
            "observed_hit": self.observed_hit,
            "negative_control": self.negative_control,
            "passed": self.passed,
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "result_id": self.result_id}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillCaseResultV1":
        wire = _exact_object(
            value,
            frozenset(
                {
                    "case_id",
                    "case_digest",
                    "expected_hit",
                    "observed_hit",
                    "negative_control",
                    "passed",
                    "authority_effect",
                    "schema_version",
                    "result_id",
                }
            ),
            "anti-skill case result",
        )
        return cls(
            case_id=_identifier(wire["case_id"], "case_id"),
            case_digest=_digest(wire["case_digest"], "case_digest"),
            expected_hit=_exact_bool(wire["expected_hit"], "expected_hit"),
            observed_hit=_exact_bool(wire["observed_hit"], "observed_hit"),
            negative_control=_exact_bool(wire["negative_control"], "negative_control"),
            passed=_exact_bool(wire["passed"], "passed"),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            result_id=_digest(wire["result_id"], "result_id"),
        )
