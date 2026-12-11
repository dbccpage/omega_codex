"""Canonical contract kinds; shared nominal types are owned by the light root.

Relocated from the legacy Python foundation. Rust parity remains unproven.
AuthorityEffect: None.
"""

from pydantic import ConfigDict
from dataclasses import field
from pydantic.dataclasses import dataclass
from enum import Enum
from omega_engine_governance.contracts import (
    AuthorityEffect, ComponentRole, ContractCategory, ContractStatus, SchemaHash,
)
from typing import List, Optional, Union
from omega_engine_governance.contracts.sealed import Sealed


class SchemaRef:
    def __init__(self, ref_str: str) -> None:
        self.ref_str = ref_str

    def __repr__(self) -> str:
        return f"SchemaRef({self.ref_str!r})"


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class BaseValidationWitness:
    validation_id: str
    schema_hash: SchemaHash
    validator_version: str


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class BaseValidationViolation:
    message: str


class MutabilityMode:
    pass


class ImmutableMode(MutabilityMode):
    def __repr__(self) -> str:
        return "Immutable"


class ControlledMode(MutabilityMode):
    def __init__(self, allowed_fields: List[str]) -> None:
        self.allowed_fields = allowed_fields

    def __repr__(self) -> str:
        return f"Controlled({self.allowed_fields!r})"


class BaseType(Sealed):
    @classmethod
    def schema(cls) -> SchemaRef:
        raise NotImplementedError()

    def validate(
        self,
    ) -> Optional[Union[BaseValidationWitness, BaseValidationViolation]]:
        raise NotImplementedError()


class ArtifactKind(Enum):
    StructureArtifact = "StructureArtifact"
    EvidenceEnvelope = "EvidenceEnvelope"
    FactEnvelope = "FactEnvelope"
    DecisionEnvelope = "DecisionEnvelope"
    ActionLicense = "ActionLicense"
    Action = "Action"
    Record = "Record"
    StateEnvelope = "StateEnvelope"
    CandidateEnvelope = "CandidateEnvelope"
    TerminalEnvelope = "TerminalEnvelope"
    CheckedTerminalEnvelope = "CheckedTerminalEnvelope"


class Capability(Enum):
    CarryLaws = "CarryLaws"
    ExecuteStateTransition = "ExecuteStateTransition"
    RuntimeMutation = "RuntimeMutation"
    OrchestrateRuntime = "OrchestrateRuntime"
    EmitAction = "EmitAction"
    ActionLicensing = "ActionLicensing"
    ApplyLift = "ApplyLift"
    Repair = "Repair"
    EmitDecision = "EmitDecision"
    PolicyInterpretation = "PolicyInterpretation"
    PolicyDefinition = "PolicyDefinition"
    Evaluation = "Evaluation"
    Validation = "Validation"
    AdmissibilityDecision = "AdmissibilityDecision"
    AuthorityPromotion = "AuthorityPromotion"
    EmitCertificate = "EmitCertificate"
    CertificateSigning = "CertificateSigning"
    StoreCertificate = "StoreCertificate"
    SelfCertification = "SelfCertification"
    TraceWriting = "TraceWriting"
    RawPayloadExposure = "RawPayloadExposure"
    PublicSigning = "PublicSigning"
    TerminalMapping = "TerminalMapping"
    Terminalization = "Terminalization"
    SolverExecution = "SolverExecution"
    CandidateGeneration = "CandidateGeneration"
    CallLlm = "CallLlm"
    MeasurementComputation = "MeasurementComputation"
    ComputePhi = "ComputePhi"
    ComputeGamma = "ComputeGamma"
    ComputeXi = "ComputeXi"
    ComputeQuotientMass = "ComputeQuotientMass"
    ComputeClosureDefect = "ComputeClosureDefect"
    ComputeCohomologicalStatus = "ComputeCohomologicalStatus"
    ComputeRefusalSignal = "ComputeRefusalSignal"
    SemanticTruthClaim = "SemanticTruthClaim"


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class CapabilityPolicy:
    forbidden: List[Capability] = field(default_factory=list)
    required: List[Capability] = field(default_factory=list)

    def forbids(self, capability: Capability) -> bool:
        return capability in self.forbidden

    def requires(self, capability: Capability) -> bool:
        return capability in self.required


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class KindDescriptor:
    category: ContractCategory
    role: ComponentRole
    authority_effect: AuthorityEffect
    capability_policy: CapabilityPolicy

# Historical Rust reference metadata, not a parity certificate.

RUST_SOURCE_PATH = "src/kinds.rs"
RUST_SOURCE_SHA256 = "ffef8493b2ed350d4ff398d56d512e1f50a34fba2b4aebed184120513f0fcdec"
PORT_STATUS = "python_foundation_relocated_rust_parity_unproven"


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }


__all__ = [
    "ArtifactKind",
    "BaseType",
    "BaseValidationViolation",
    "BaseValidationWitness",
    "Capability",
    "CapabilityPolicy",
    "ControlledMode",
    "ImmutableMode",
    "KindDescriptor",
    "MutabilityMode",
    "SchemaRef",
    "RUST_SOURCE_PATH",
    "RUST_SOURCE_SHA256",
    "PORT_STATUS",
    "source_identity",
]
