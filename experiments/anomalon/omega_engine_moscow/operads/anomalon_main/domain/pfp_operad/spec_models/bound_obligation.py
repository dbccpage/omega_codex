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
from .source_byte_span import SourceByteSpan
from .nominal_colour import NominalColour
class BoundObligation(SpecificationMetadata):
    obligation_id: Identifier
    kind: Identifier
    subject_artifact_ids: Annotated[tuple[Identifier, ...], Field(min_length=1, max_length=32)]
    evidence_artifact_id: Identifier
    verification_status: Literal["declared_unverified"] = "declared_unverified"

