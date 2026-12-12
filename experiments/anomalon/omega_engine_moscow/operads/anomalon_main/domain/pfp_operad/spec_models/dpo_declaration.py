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
class DPODeclaration(SpecificationMetadata):
    declaration_id: Identifier
    owner: Literal["omega_engine_pfp.domain.rewriting.finite_dpo.apply_registered_rule"] = DPO_OWNER
    owner_source_artifact_id: Identifier
    supported_schema: Literal["finite-attributed-directed-graph-identity-key-monic-v1"]
    rule_artifact_id: Identifier
    schema_artifact_id: Identifier
    left_artifact_id: Identifier
    interface_artifact_id: Identifier
    right_artifact_id: Identifier
    host_artifact_id: Identifier
    match_artifact_id: Identifier
    obligations: Annotated[tuple[BoundObligation, ...], Field(min_length=10, max_length=32)]
    verification_status: Literal["declaration_only_no_rewrite_or_confluence_verified"] = (
        "declaration_only_no_rewrite_or_confluence_verified"
    )

    @model_validator(mode="after")
    def complete_artifact_obligations(self) -> Self:
        _unique(self.obligations, "obligation_id")
        kinds = [obligation.kind for obligation in self.obligations]
        if len(kinds) != len(set(kinds)) or not DPO_OBLIGATIONS <= set(kinds):
            raise ValueError(
                "DPO obligations must uniquely cover the declared structural and confluence duties"
            )
        required = {
            self.rule_artifact_id,
            self.schema_artifact_id,
            self.left_artifact_id,
            self.interface_artifact_id,
            self.right_artifact_id,
            self.host_artifact_id,
            self.match_artifact_id,
        }
        for obligation in self.obligations:
            if not required <= set(obligation.subject_artifact_ids):
                raise ValueError(
                    "each DPO obligation must bind the entire declared rewrite context"
                )
        return self

