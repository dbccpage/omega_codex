from __future__ import annotations

from dataclasses import dataclass

from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import DocumentId


@dataclass(frozen=True, slots=True)
class DocumentRevisionKey:
    """Immutable value object representing an exact document revision."""

    document_id: DocumentId
    raw_digest: ContentDigest

    def __post_init__(self) -> None:
        if not isinstance(self.document_id, DocumentId):
            raise TypeError(
                f"document_id must be DocumentId, got {type(self.document_id).__name__}"
            )
        if not isinstance(self.raw_digest, ContentDigest):
            raise TypeError(
                f"raw_digest must be ContentDigest, got {type(self.raw_digest).__name__}"
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.document_id == other.document_id and self.raw_digest == other.raw_digest

    def __hash__(self) -> int:
        return hash((type(self), self.document_id, self.raw_digest))
