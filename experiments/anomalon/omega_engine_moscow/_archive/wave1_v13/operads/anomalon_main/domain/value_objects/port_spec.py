"""PortSpecV3 Value Object for OEWAS V3.
========================================

Validated value object describing an operad input or output port.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

from ..errors import DomainInvariantError
from .content_digest import ContentDigest
from .identifier import ColourId, SchemaRef


@dataclass(frozen=True, slots=True)
class PortSpecV3:
    name: str
    colour_id: ColourId
    schema_ref: SchemaRef
    schema_digest: ContentDigest
    validator_ref: str
    validator_digest: ContentDigest

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or isinstance(self.name, bool):
            raise TypeError(f"Port name must be a string, got {type(self.name).__name__}")
        stripped_name = self.name.strip()
        if not stripped_name:
            raise DomainInvariantError(
                code="INVALID_PORT_NAME",
                message="Port name must be a non-empty string",
                locus="PortSpecV3.__post_init__",
            )
        if len(stripped_name) > 512:
            raise DomainInvariantError(
                code="PORT_NAME_TOO_LONG",
                message="Port name exceeds maximum length of 512 characters",
                locus="PortSpecV3.__post_init__",
            )
        object.__setattr__(self, "name", stripped_name)

        if not isinstance(self.colour_id, ColourId):
            raise TypeError(f"colour_id must be ColourId, got {type(self.colour_id).__name__}")
        if not isinstance(self.schema_ref, SchemaRef):
            raise TypeError(f"schema_ref must be SchemaRef, got {type(self.schema_ref).__name__}")
        if not isinstance(self.schema_digest, ContentDigest):
            raise TypeError(f"schema_digest must be ContentDigest, got {type(self.schema_digest).__name__}")
        if not isinstance(self.validator_ref, str) or isinstance(self.validator_ref, bool):
            raise TypeError(f"validator_ref must be a string, got {type(self.validator_ref).__name__}")
        if not isinstance(self.validator_digest, ContentDigest):
            raise TypeError(f"validator_digest must be ContentDigest, got {type(self.validator_digest).__name__}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.name == other.name
            and self.colour_id == other.colour_id
            and self.schema_ref == other.schema_ref
            and self.schema_digest == other.schema_digest
            and self.validator_ref == other.validator_ref
            and self.validator_digest == other.validator_digest
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.name,
            self.colour_id,
            self.schema_ref,
            self.schema_digest,
            self.validator_ref,
            self.validator_digest,
        ))


__all__ = ["PortSpecV3"]
