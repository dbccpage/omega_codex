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
from .bound_obligation import BoundObligation
from .congruence_ideal import CongruenceIdeal
class OperatorSignature(SpecificationMetadata):
    operator_id: Identifier
    input_colours: Annotated[tuple[Identifier, ...], Field(max_length=32)]
    output_colour: Identifier
    polarity: Literal["constructive", "annihilator", "interrogative", "verifier"]
    effect_class: Literal["pure", "provider", "clock", "signing", "external_write"]
    work_limit: Positive
    semantics_artifact_id: Identifier
    ideal_ids: Annotated[tuple[Identifier, ...], Field(max_length=32)] = ()
    equivariance: BoundObligation

    @model_validator(mode="after")
    def semantic_binding(self) -> Self:
        if self.semantics_artifact_id not in self.equivariance.subject_artifact_ids:
            raise ValueError("equivariance obligation must bind this operation")
        return self

