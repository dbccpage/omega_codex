"""Domain Event for Staged Change Proposal.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.events.domain_event import DomainEvent


@dataclass(frozen=True, slots=True)
class ChangeProposalStaged(DomainEvent):
    """Emitted when a change proposal is successfully staged."""
