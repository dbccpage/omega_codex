"""Agent Lineage Aggregate Root.

AuthorityEffect: None.
"""

from dataclasses import dataclass, field

from omega_engine_governance.domain.shared_kernel.entities.aggregate_root import AggregateRoot
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from .capability_token import CapabilityToken
from .identity_status import IdentityStatus


@dataclass(slots=True, eq=False)
class AgentLineage(AggregateRoot[Identifier]):
    """Aggregate root managing agent identity, cryptographic code hash, and bounded capabilities."""

    agent_name: str = ""
    code_hash: Digest | None = None
    status: IdentityStatus = IdentityStatus.ACTIVE
    capabilities: list[CapabilityToken] = field(default_factory=list)

    def grant_capability(self, token: CapabilityToken) -> None:
        if self.status == IdentityStatus.REVOKED:
            raise DomainInvariantError("AGENT_REVOKED", "Cannot grant capability to revoked agent")
        self.capabilities.append(token)
