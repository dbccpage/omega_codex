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
from .operator_signature import OperatorSignature
from .leaf_node import LeafNode
from .graft_node import GraftNode
from .null_tree_node import NullTreeNode
from .graft_tree import GraftTree, TreeNode
from .dpo_declaration import DPODeclaration
from .tensor_factor import TensorFactor
class FiniteFiber(SpecificationMetadata):
    fiber_id: Identifier
    base_observation_artifact_id: Identifier
    dimension: Positive
    tensor_factors: Annotated[tuple[TensorFactor, ...], Field(max_length=16)]
    interpretation_artifact_id: Identifier
    semantic_status: Literal["finite_model_declaration_only"] = "finite_model_declaration_only"

    @model_validator(mode="after")
    def declared_dimension_product(self) -> Self:
        _unique(self.tensor_factors, "factor_id")
        product = 1
        for factor in self.tensor_factors:
            product *= factor.dimension
            if product > 1_048_576:
                raise ValueError("declared tensor dimension exceeds metadata bound")
        if product != self.dimension:
            raise ValueError("fiber dimension must equal its declared factor-dimension product")
        return self

