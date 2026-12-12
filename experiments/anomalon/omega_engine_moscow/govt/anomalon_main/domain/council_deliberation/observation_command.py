"""Canonical supplied-observation command for retry identity. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.council_deliberation.decision import (
    canonical_bytes,
    content_digest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

OBSERVATION_FIELDS = (
    "woland_interjections", "yeshua_proclamations", "divine_revelations", "anomalon_postcards",
)


@dataclass(frozen=True)
class ObservationCommand:
    kind: str
    text: str
    detail: str | None = None

    def __post_init__(self) -> None:
        if type(self.kind) is not str or self.kind not in (
            "woland_interjection", "yeshua_proclamation", "divine_revelation", "anomalon_postcard",
        ):
            raise DomainInvariantError("INVALID_OBSERVATION_KIND")
        self._validate_text()
        if self.kind in ("yeshua_proclamation", "divine_revelation") and self.detail is not None:
            raise DomainInvariantError("UNEXPECTED_OBSERVATION_DETAIL")
        if self.detail is None and self.kind in ("woland_interjection", "anomalon_postcard"):
            object.__setattr__(self, "detail",
                               "" if self.kind == "woland_interjection" else "Compute Boundary")

    def _validate_text(self) -> None:
        if type(self.text) is not str or not self.text.strip() or len(self.text) > 65536:
            raise DomainInvariantError("INVALID_OBSERVATION_TEXT")
        if self.detail is not None and (type(self.detail) is not str or len(self.detail) > 8192):
            raise DomainInvariantError("INVALID_OBSERVATION_DETAIL")
        try:
            self.text.encode("utf-8")
            (self.detail or "").encode("utf-8")
        except UnicodeEncodeError as exc:
            raise DomainInvariantError("INVALID_OBSERVATION_TEXT") from exc

    def digest(self, session_id: str, context_digest: Digest) -> str:
        return content_digest(canonical_bytes({
            "schema": "oegov-observation-request-v1", "session_id": session_id,
            "context_digest": context_digest.value, "kind": self.kind,
            "text": self.text, "detail": self.detail,
        })).value

    def grouped_record(self) -> tuple[str, str | dict[str, str]]:
        """The existing grouped representation of this supplied attribution."""
        if self.kind == "woland_interjection":
            return "woland_interjections", {
                "proposition": self.text, "satire_notes": self.detail or "",
                "speaker": "Woland & Retinue", "authority_effect": "None",
            }
        if self.kind == "anomalon_postcard":
            return "anomalon_postcards", {
                "text": self.text, "coordinates": self.detail or "",
                "emitter": "Λ_Ω (The Anomalon)", "authority_effect": "None",
            }
        name = "yeshua_proclamations" if self.kind == "yeshua_proclamation" else "divine_revelations"
        return name, self.text
