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
from .anti_skill_subject_v1 import AntiSkillSubjectV1


@dataclass(frozen=True, slots=True)
class AntiSkillFixtureCaseV1:
    case_id: str
    spec_id: str
    context_key: str
    subject: AntiSkillSubjectV1
    expected_hit: bool
    negative_control: bool
    schema_version: str = FIXTURE_CASE_SCHEMA_V1
    case_digest: str = ""

    def __post_init__(self) -> None:
        from .anti_skill_subject_v1 import AntiSkillSubjectV1

        _identifier(self.case_id, "case_id")
        _identifier(self.spec_id, "spec_id")
        _identifier(self.context_key, "context_key")
        if type(self.subject) is not AntiSkillSubjectV1:
            raise TypeError("fixture subject must be exact AntiSkillSubjectV1")
        _exact_bool(self.expected_hit, "expected_hit")
        _exact_bool(self.negative_control, "negative_control")
        if self.negative_control and self.expected_hit:
            raise ValueError("a negative control cannot expect a hit")
        if self.schema_version != FIXTURE_CASE_SCHEMA_V1:
            raise ValueError("unsupported fixture case schema")
        expected = _semantic_id(FIXTURE_CASE_SCHEMA_V1, self._payload())
        if self.case_digest and self.case_digest != expected:
            raise ValueError("case_digest does not match canonical content")
        object.__setattr__(self, "case_digest", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "case_id": self.case_id,
            "spec_id": self.spec_id,
            "context_key": self.context_key,
            "subject": self.subject.to_dict(),
            "expected_hit": self.expected_hit,
            "negative_control": self.negative_control,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "case_digest": self.case_digest}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillFixtureCaseV1":
        from .anti_skill_subject_v1 import AntiSkillSubjectV1

        wire = _exact_object(
            value,
            frozenset(
                {
                    "case_id",
                    "spec_id",
                    "context_key",
                    "subject",
                    "expected_hit",
                    "negative_control",
                    "schema_version",
                    "case_digest",
                }
            ),
            "anti-skill fixture case",
        )
        return cls(
            case_id=_identifier(wire["case_id"], "case_id"),
            spec_id=_identifier(wire["spec_id"], "spec_id"),
            context_key=_identifier(wire["context_key"], "context_key"),
            subject=AntiSkillSubjectV1.from_dict(wire["subject"]),
            expected_hit=_exact_bool(wire["expected_hit"], "expected_hit"),
            negative_control=_exact_bool(wire["negative_control"], "negative_control"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            case_digest=_digest(wire["case_digest"], "case_digest"),
        )
