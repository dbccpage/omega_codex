"""Observation Record Entity.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.entities.entity import Entity
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp


@dataclass(slots=True, eq=False)
class ObservationRecord(Entity[Identifier]):
    """Entity capturing a verified observation."""

    locator: str = ""
    digest: Digest | None = None
    recorded_at: UtcTimestamp | None = None

    def __init__(self, locator: str, digest: Digest, recorded_at: UtcTimestamp, obs_id: str | None = None) -> None:
        self.id = Identifier(obs_id or f"obs-{digest.value[:16]}")
        self.locator = locator
        self.digest = digest
        self.recorded_at = recorded_at
