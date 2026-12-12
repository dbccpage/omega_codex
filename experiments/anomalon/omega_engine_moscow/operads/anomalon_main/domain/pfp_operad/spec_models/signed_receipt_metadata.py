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
from .density_declaration import DensityDeclaration
from .partial_trace_rg_step import PartialTraceRGStep
from .receipt_common import ReceiptCommon
from .unsigned_benchmark_receipt_metadata import UnsignedBenchmarkReceiptMetadata
class SignedReceiptMetadata(ReceiptCommon):
    kind: Literal["signed_metadata"]
    algorithm: Literal["Ed25519"]
    public_key_hex: Annotated[StrictStr, Field(pattern=r"^[0-9a-f]{64}$")]
    signature_hex: Annotated[StrictStr, Field(pattern=r"^[0-9a-f]{128}$")]
    signed_payload_artifact_id: Identifier
    trust_policy_artifact_id: Identifier
    verifier_source_artifact_id: Identifier
    signature_status: Literal["supplied_not_cryptographically_verified"] = (
        "supplied_not_cryptographically_verified"
    )

