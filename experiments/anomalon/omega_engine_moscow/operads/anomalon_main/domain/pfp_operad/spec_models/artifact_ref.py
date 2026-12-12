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
class ArtifactRef(SpecificationMetadata):
    artifact_id: Identifier
    path: Annotated[StrictStr, Field(min_length=1, max_length=4096)]
    sha256: Digest
    byte_length: Natural
    media_type: Annotated[StrictStr, Field(min_length=1, max_length=128)]

