from __future__ import annotations

from dataclasses import dataclass

from ..errors import DomainInvariantError
from ..value_objects.content_digest import ContentDigest
from .domain_event_v3 import DomainEventV3


@dataclass(frozen=True, slots=True)
class CatalogCompiledV3(DomainEventV3):
    catalog_id: str = ""
    epoch: int = 1
    total_skills: int = 0
    total_operations: int = 0
    catalog_digest: ContentDigest = ContentDigest.empty_sha256()

    def __post_init__(self) -> None:
        DomainEventV3.__post_init__(self)
        if not isinstance(self.catalog_id, str) or not self.catalog_id.strip():
            raise DomainInvariantError(
                code="INVALID_CATALOG_ID",
                message="catalog_id must be a non-empty string",
                locus="CatalogCompiledV3.__post_init__",
            )
        if isinstance(self.epoch, bool) or not isinstance(self.epoch, int) or self.epoch < 0:
            raise DomainInvariantError(
                code="INVALID_CATALOG_EPOCH",
                message=f"epoch must be non-negative integer, got {self.epoch!r}",
                locus="CatalogCompiledV3.__post_init__",
            )
        if (
            isinstance(self.total_skills, bool)
            or not isinstance(self.total_skills, int)
            or self.total_skills < 0
        ):
            raise DomainInvariantError(
                code="INVALID_SKILL_COUNT",
                message=f"total_skills must be non-negative integer, got {self.total_skills!r}",
                locus="CatalogCompiledV3.__post_init__",
            )
        if (
            isinstance(self.total_operations, bool)
            or not isinstance(self.total_operations, int)
            or self.total_operations < 0
        ):
            raise DomainInvariantError(
                code="INVALID_OPERATION_COUNT",
                message=f"total_operations must be non-negative integer, got {self.total_operations!r}",
                locus="CatalogCompiledV3.__post_init__",
            )
        if not isinstance(self.catalog_digest, ContentDigest):
            raise TypeError(
                f"catalog_digest must be ContentDigest, got {type(self.catalog_digest).__name__}"
            )
