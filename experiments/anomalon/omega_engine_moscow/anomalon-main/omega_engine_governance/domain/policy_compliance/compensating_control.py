"""Compensating Control Entity.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.entities.entity import Entity
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier


@dataclass(slots=True, eq=False)
class CompensatingControl(Entity[Identifier]):
    """Entity representing a specific compensating control."""

    description: str = ""

    def __init__(self, control_id: str | Identifier, description: str) -> None:
        ident = control_id if isinstance(control_id, Identifier) else Identifier(control_id)
        self.id = ident
        self.description = description
