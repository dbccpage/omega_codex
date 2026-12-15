from __future__ import annotations

from dataclasses import dataclass, field

from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.change_control.change_proposal import ChangeProposal


@dataclass(slots=True)
class InMemoryChangeRepository:
    _store: dict[str, ChangeProposal] = field(default_factory=dict)

    def save(self, proposal: ChangeProposal) -> None:
        self._store[proposal.id.value] = proposal

    def get(self, proposal_id: Identifier) -> ChangeProposal | None:
        return self._store.get(proposal_id.value)
