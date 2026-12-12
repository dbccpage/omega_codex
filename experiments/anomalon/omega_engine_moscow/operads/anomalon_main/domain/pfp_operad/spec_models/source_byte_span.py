from __future__ import annotations
from typing import Annotated, Literal, Self
from ._types import (
    DENSITY_OWNER,
    DPO_OBLIGATIONS,
    DPO_OWNER,
    BaseModel,
    ConfigDict,
    Digest,
    Field,
    Identifier,
    Natural,
    Positive,
    RationalToken,
    StrictInt,
    StrictStr,
    _artifact_references,
    _canonical_rational,
    _require_owner_source,
    _unique,
    _unique_json_object,
    hashlib,
    model_validator,
)
from .specification_metadata import SpecificationMetadata
from .artifact_ref import ArtifactRef
from .source_document import SourceDocument
class SourceByteSpan(SpecificationMetadata):
    span_id: Identifier
    source_id: Identifier
    source_sha256: Digest
    start_byte: Natural
    end_byte: Natural
    span_sha256: Digest
    colour: Identifier

    @model_validator(mode="after")
    def nonempty_interval(self) -> Self:
        if self.start_byte >= self.end_byte:
            raise ValueError("source span must be a nonempty half-open byte interval")
        return self

