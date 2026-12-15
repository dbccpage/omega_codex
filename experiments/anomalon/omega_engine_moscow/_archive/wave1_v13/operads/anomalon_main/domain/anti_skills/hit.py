"""AntiSkillHitV1 domain model.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .constants import AUTHORITY_EFFECT_NONE
from .wire_schemas import (
    HIT_DISPOSITIONS,
    HIT_SCHEMA_V1,
    _digest,
    _exact_object,
    _identifier,
    _semantic_id,
    _string_tuple,
    _text,
    _wire_tuple,
)


@dataclass(frozen=True, slots=True)
class AntiSkillHitV1:
    spec_id: str
    failure_code: str
    disposition: str
    subject_id: str
    protected_fields: tuple[str, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = HIT_SCHEMA_V1
    hit_id: str = ""

    def __post_init__(self) -> None:
        _identifier(self.spec_id, "spec_id")
        _identifier(self.failure_code, "failure_code")
        if self.disposition not in HIT_DISPOSITIONS:
            raise ValueError("hit disposition is not closed")
        _digest(self.subject_id, "subject_id")
        object.__setattr__(
            self,
            "protected_fields",
            _string_tuple(self.protected_fields, "protected_fields", identifiers=True),
        )
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("anti-skill hit authority_effect must be None")
        if self.schema_version != HIT_SCHEMA_V1:
            raise ValueError("unsupported anti-skill hit schema")
        expected = _semantic_id(HIT_SCHEMA_V1, self._payload())
        if self.hit_id and self.hit_id != expected:
            raise ValueError("hit_id does not match canonical content")
        object.__setattr__(self, "hit_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "failure_code": self.failure_code,
            "disposition": self.disposition,
            "subject_id": self.subject_id,
            "protected_fields": list(self.protected_fields),
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "hit_id": self.hit_id}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillHitV1":
        wire = _exact_object(
            value,
            frozenset(
                {
                    "spec_id",
                    "failure_code",
                    "disposition",
                    "subject_id",
                    "protected_fields",
                    "authority_effect",
                    "schema_version",
                    "hit_id",
                }
            ),
            "anti-skill hit",
        )
        return cls(
            spec_id=_identifier(wire["spec_id"], "spec_id"),
            failure_code=_identifier(wire["failure_code"], "failure_code"),
            disposition=_text(wire["disposition"], "disposition"),
            subject_id=_digest(wire["subject_id"], "subject_id"),
            protected_fields=_wire_tuple(
                wire["protected_fields"], "protected_fields", identifiers=True
            ),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            hit_id=_digest(wire["hit_id"], "hit_id"),
        )
