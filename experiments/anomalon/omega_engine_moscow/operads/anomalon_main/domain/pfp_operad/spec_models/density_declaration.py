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
from .finite_fiber import FiniteFiber
from .epistemic_bundle_declaration import EpistemicBundleDeclaration
class DensityDeclaration(SpecificationMetadata):
    density_id: Identifier
    fiber_id: Identifier
    dimension: Positive
    coefficient_domain: Literal["Q(i)"] = "Q(i)"
    matrix_artifact_id: Identifier
    owner: Literal["omega_quantum_physics::density_matrix::ExactDensityMatrix"] = DENSITY_OWNER
    owner_source_artifact_id: Identifier
    obligations: Annotated[tuple[BoundObligation, ...], Field(min_length=3, max_length=16)]
    verification_status: Literal["matrix_not_loaded_hermiticity_trace_psd_not_verified"] = (
        "matrix_not_loaded_hermiticity_trace_psd_not_verified"
    )

    @model_validator(mode="after")
    def declared_density_duties(self) -> Self:
        _unique(self.obligations, "obligation_id")
        kinds = [obligation.kind for obligation in self.obligations]
        if len(kinds) != len(set(kinds)) or not {
            "hermiticity",
            "trace_one",
            "positive_semidefinite",
        } <= set(kinds):
            raise ValueError(
                "density declaration needs distinct hermiticity, trace-one and PSD obligations"
            )
        if any(
            self.matrix_artifact_id not in obligation.subject_artifact_ids
            for obligation in self.obligations
        ):
            raise ValueError("density obligations must bind their matrix artifact")
        return self

