from __future__ import annotations

from dataclasses import dataclass, field

from omega_engine_governance.domain.evidence_custody.evidence_binding import EvidenceBinding


@dataclass(slots=True)
class InMemoryEvidenceVault:
    _bindings: dict[str, EvidenceBinding] = field(default_factory=dict)

    def save(self, binding: EvidenceBinding) -> None:
        self._bindings[binding.id.value] = binding

    def get_by_subject(self, subject_id: str) -> list[EvidenceBinding]:
        return [b for b in self._bindings.values() if b.subject_id == subject_id]
