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
from .anti_skill_case_result_v1 import AntiSkillCaseResultV1


@dataclass(frozen=True, slots=True)
class AntiSkillEvaluationReceiptV2:
    spec_digest: str
    fixture_bank_id: str
    implementation_digest: str
    case_results: tuple[AntiSkillCaseResultV1, ...]
    context_keys: tuple[str, ...]
    outcome: str
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = EVALUATION_RECEIPT_SCHEMA_V2
    receipt_id: str = ""

    def __post_init__(self) -> None:
        from .anti_skill_case_result_v1 import AntiSkillCaseResultV1

        _digest(self.spec_digest, "spec_digest")
        _digest(self.fixture_bank_id, "fixture_bank_id")
        _digest(self.implementation_digest, "implementation_digest")
        if type(self.case_results) is not tuple or not self.case_results:
            raise TypeError("evaluation receipt requires exact case results")
        if any((type(result) is not AntiSkillCaseResultV1 for result in self.case_results)):
            raise TypeError("evaluation receipt contains a non-exact case result")
        if tuple(sorted(self.case_results, key=lambda item: item.case_id)) != self.case_results:
            raise ValueError("case results must be sorted by case_id")
        if len({result.case_id for result in self.case_results}) != len(self.case_results):
            raise ValueError("case result ids must be unique")
        object.__setattr__(
            self, "context_keys", _string_tuple(self.context_keys, "context_keys", identifiers=True)
        )
        if len(self.context_keys) < 2:
            raise ValueError("evaluation requires independent fixture contexts")
        computed_outcome = (
            "COMPUTED_PASS"
            if all((result.passed for result in self.case_results))
            else "COMPUTED_FAIL"
        )
        if self.outcome != computed_outcome:
            raise ValueError("evaluation outcome is not independently derived")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("evaluation receipt authority_effect must be None")
        if self.schema_version != EVALUATION_RECEIPT_SCHEMA_V2:
            raise ValueError("unsupported evaluation receipt schema")
        expected = _semantic_id(EVALUATION_RECEIPT_SCHEMA_V2, self._payload())
        if self.receipt_id and self.receipt_id != expected:
            raise ValueError("receipt_id does not match canonical content")
        object.__setattr__(self, "receipt_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "spec_digest": self.spec_digest,
            "fixture_bank_id": self.fixture_bank_id,
            "implementation_digest": self.implementation_digest,
            "case_results": [result.to_dict() for result in self.case_results],
            "context_keys": list(self.context_keys),
            "outcome": self.outcome,
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "receipt_id": self.receipt_id}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillEvaluationReceiptV2":
        from .anti_skill_case_result_v1 import AntiSkillCaseResultV1

        wire = _exact_object(
            value,
            frozenset(
                {
                    "spec_digest",
                    "fixture_bank_id",
                    "implementation_digest",
                    "case_results",
                    "context_keys",
                    "outcome",
                    "authority_effect",
                    "schema_version",
                    "receipt_id",
                }
            ),
            "anti-skill evaluation receipt v2",
        )
        if type(wire["case_results"]) is not list:
            raise ValueError("case_results must be an exact JSON array")
        return cls(
            spec_digest=_digest(wire["spec_digest"], "spec_digest"),
            fixture_bank_id=_digest(wire["fixture_bank_id"], "fixture_bank_id"),
            implementation_digest=_digest(wire["implementation_digest"], "implementation_digest"),
            case_results=tuple(
                (AntiSkillCaseResultV1.from_dict(item) for item in wire["case_results"])
            ),
            context_keys=_wire_tuple(wire["context_keys"], "context_keys", identifiers=True),
            outcome=_text(wire["outcome"], "outcome"),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            receipt_id=_digest(wire["receipt_id"], "receipt_id"),
        )
