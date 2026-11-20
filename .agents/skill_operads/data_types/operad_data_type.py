"""Operad Data Type: Pydantic models for multi-category operad structures and registries.

AuthorityEffect: None.

Defines the complete typed schema for coloured planar multicategories, operad
signatures, composition matrices, agent capability slices, operand registries,
evidence traces, episode sink baselines, and capability catalogs under
`.agents/skill_operads/`.
"""

from __future__ import annotations

import json
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Annotated, Any, ClassVar, Dict, List, Literal, Optional, Union

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictFloat,
    StrictInt,
    StrictStr,
    field_validator,
    model_validator,
)

# ---------------------------------------------------------------------------
# Core Enums & Known Literals
# ---------------------------------------------------------------------------

class AuthorityEffect(str, Enum):
    """Authority effect of the artifact; invariant across the workspace as 'None' or 'none'."""
    NONE = "None"
    none = "none"


class OperadColour(str, Enum):
    """The 10 canonical colours (sorts) of the OEWAS coloured planar multicategory."""
    AUDIT = "Audit"
    CODE = "Code"
    CONTRACT = "Contract"
    DIAGRAM = "Diagram"
    LEDGER = "Ledger"
    PAPER = "Paper"
    POST = "Post"
    PROOF = "Proof"
    RECEIPT = "Receipt"
    STATE = "State"


class ResidualEffectKind(str, Enum):
    """Standardized algebraic residual effect classifications."""
    CONTRACTIVE = "contractive"
    EXACT = "exact"
    EXACT_RECEIPT = "exact_receipt"
    PRESERVING = "preserving"
    DIAGNOSTIC = "diagnostic"
    UNKNOWN = "unknown"
    RESIDUAL_UNKNOWN = "residual_unknown"
    EXACT_RATIONAL_CERTIFICATE = "ExactRationalCertificate"


class ObstructionClass(str, Enum):
    """Known obstruction classes for registered operands."""
    EXACT_REPAIR = "ExactRepair"
    CLOSED_RESIDUAL = "ClosedResidual"
    OPEN_OBSTRUCTION = "OpenObstruction"


class MetaSkillStatus(str, Enum):
    """Lifecycle status for synthesized meta-skills."""
    PROVISIONAL = "provisional"
    PROMOTED = "promoted"
    CERTIFIED = "certified"
    RETIRED = "retired"


# ---------------------------------------------------------------------------
# Base Model Configuration
# ---------------------------------------------------------------------------

class OperadBaseModel(BaseModel):
    """Base model for all operad data types with strict field validation."""
    model_config = ConfigDict(
        extra="ignore",
        populate_by_name=True,
        use_enum_values=True,
        validate_assignment=True,
    )


# ---------------------------------------------------------------------------
# 1. Operad Signature Models (operad_signature.json)
# ---------------------------------------------------------------------------

class OperadOperation(OperadBaseModel):
    """Multi-ary operation / morphism K : (T_1, ..., T_n) -> T_out in the multicategory."""
    skill_id: StrictStr = Field(description="Unique identifier for the skill/operation")
    name: StrictStr = Field(description="Human-readable name or identifier")
    arity: StrictInt = Field(ge=0, description="Number of source input slots")
    source_colours: List[StrictStr] = Field(description="Ordered list of input colour sorts")
    target_colour: StrictStr = Field(description="Output colour sort")
    residual_effect: Optional[StrictStr] = Field(default=None, description="Algebraic residual effect contract")
    equivariant: Optional[StrictBool] = Field(default=None, description="Whether symmetric Sn action is admitted")
    agent_scope: Optional[List[StrictStr]] = Field(default=None, description="Agents permitted to execute this operation")
    description: Optional[StrictStr] = Field(default=None, description="Description of the operation semantics")
    source_digest: Optional[StrictStr] = Field(default=None, description="SHA256 digest of source definition")
    source_path: Optional[StrictStr] = Field(default=None, description="Path to canonical source implementation")

    @field_validator("source_colours")
    @classmethod
    def validate_arity_matches_sources(cls, v: List[str], info: Any) -> List[str]:
        # Arity must match length of source_colours when both present
        arity = info.data.get("arity")
        if arity is not None and len(v) != arity:
            raise ValueError(f"source_colours length ({len(v)}) must match arity ({arity})")
        return v


class OperadIdentityOperation(OperadOperation):
    """Pure identity pass-through morphism id_c : (c) -> c."""
    arity: StrictInt = Field(default=1, description="Identity arity is always 1")
    equivariant: StrictBool = Field(default=True, description="Identities are unconditionally equivariant")


class OperadSignature(OperadBaseModel):
    """Full signature of the coloured operad: colour dictionary, identities, and operations."""
    colours: Dict[StrictStr, StrictStr] = Field(
        description="Map of admitted colour sort names to their structural definitions"
    )
    identities: List[OperadOperation] = Field(
        default_factory=list,
        description="Identity operations for each colour sort"
    )
    operations: List[OperadOperation] = Field(
        description="All multi-ary operations admitted to the operad"
    )


# ---------------------------------------------------------------------------
# 2. Composition Matrix Models (composition_matrix.json)
# ---------------------------------------------------------------------------

class Composition(OperadBaseModel):
    """Partial multi-ary composition entry: outer o_slot inner -> composite_id."""
    outer: StrictStr = Field(description="Outer operation skill_id")
    slot: StrictInt = Field(ge=1, description="1-indexed slot in outer operation where inner is plugged")
    inner: StrictStr = Field(description="Inner operation skill_id")
    composite_id: StrictStr = Field(description="Identifier for the resulting composite morphism")
    type_valid: StrictBool = Field(description="Whether output colour of inner matches slot colour of outer")
    source_colours: List[StrictStr] = Field(description="Combined source colours after substitution")
    target_colour: StrictStr = Field(description="Resulting target colour (matches outer target)")


class EvidenceGate(OperadBaseModel):
    """Gate specification for promoting synthesized meta-skills."""
    diagnostic_sample_target: Optional[StrictInt] = Field(default=None, description="Number of diagnostic samples required")
    note: Optional[StrictStr] = Field(default=None, description="Epistemic constraint note")


class SynthesizedMetaSkill(OperadBaseModel):
    """Synthesized composite operation produced by operadic contraction."""
    id: StrictStr = Field(description="Synthesized skill identifier")
    name: StrictStr = Field(description="Human-readable synthesized skill name")
    source_colours: List[StrictStr] = Field(description="Input colours")
    target_colour: StrictStr = Field(description="Output colour")
    description: Optional[StrictStr] = Field(default=None, description="Functional summary")
    status: Optional[StrictStr] = Field(default="provisional", description="Promotion status")
    evidence_gate: Optional[EvidenceGate] = Field(default=None, description="Promotion requirements")


class CompositionMatrix(OperadBaseModel):
    """Multi-ary composition table, synthesized meta-skills, and associativity rules."""
    compositions: List[Composition] = Field(description="Admitted partial composition pairs")
    synthesized_meta_skills: List[SynthesizedMetaSkill] = Field(
        default_factory=list,
        description="Higher-order synthesized composite operations"
    )
    associativity_laws: List[Dict[str, Any]] = Field(
        default_factory=list,
        description="Certified operadic associativity equations"
    )
    composites: List[Dict[str, Any]] = Field(
        default_factory=list,
        description="Pre-computed composite operation terms"
    )


# ---------------------------------------------------------------------------
# 3. Agent Capability Slices Models (agent_capability_slices.json)
# ---------------------------------------------------------------------------

class AgentCapabilitySlice(OperadBaseModel):
    """Slice of the operad licensed to a particular agent persona."""
    sub_operad: List[StrictStr] = Field(description="Colours the agent is authorized to observe/produce")
    licensed_skills: List[StrictStr] = Field(description="Skill IDs the agent is licensed to invoke")


class AgentCapabilitySlicesManifest(OperadBaseModel):
    """Registry mapping agent IDs to their authorized operad slices."""
    agents: Dict[str, AgentCapabilitySlice] = Field(
        description="Map of agent_id to authorized sub-operad and skill set"
    )


# ---------------------------------------------------------------------------
# 4. Operand Registry Models (operand_registry.json)
# ---------------------------------------------------------------------------

class ObstructionSignature(OperadBaseModel):
    """Algebraic signature of the defect or boundary condition targeted by an operand."""
    carrier_kind: Optional[StrictStr] = None
    phi_1_positive: Optional[StrictBool] = None
    gamma_2_zero: Optional[StrictBool] = None
    opening_ddc: Optional[StrictStr] = None


class OperandProvenance(OperadBaseModel):
    """Execution provenance for how the operand was extracted or discovered."""
    source_id: Optional[StrictStr] = None
    run_ids: Optional[List[StrictStr]] = None
    step_hashes: Optional[List[StrictStr]] = None


class OperandEvidence(OperadBaseModel):
    """Empirical replay and verification evidence counts."""
    success_count: Optional[StrictInt] = None
    stall_count: Optional[StrictInt] = None
    replay_pairs: Optional[List[StrictInt]] = None


class Operand(OperadBaseModel):
    """Atomic prompt instruction or repair strategy operand pluggable into agent context."""
    operand_id: StrictStr = Field(description="Unique operand identifier (e.g. op_exact_cochain_coboundary_repair)")
    title: StrictStr = Field(description="Human-readable title")
    description: StrictStr = Field(description="Summary of operand effect")
    text: StrictStr = Field(description="Executable prompt instruction text")
    prompt_injection_text: Optional[StrictStr] = Field(default=None, description="Full injection text template")
    source_colour: Optional[StrictStr] = Field(default=None, description="Input sort")
    source_colours: Optional[List[StrictStr]] = Field(default=None, description="Input sorts list")
    target_colour: Optional[StrictStr] = Field(default=None, description="Output sort")
    obstruction_class: Optional[StrictStr] = Field(default=None, description="Class of obstruction addressed")
    obstruction_signature: Optional[Union[ObstructionSignature, Dict[str, Any]]] = None
    ddc_motif: Optional[StrictStr] = Field(default=None, description="DDC trace motif (e.g. CR, RR)")
    content_bytes_len: Optional[StrictInt] = Field(default=None, description="Byte length of payload")
    token_estimate: Optional[StrictInt] = Field(default=None, description="Token estimate for context budget")
    preconditions: Optional[List[StrictStr]] = Field(default=None, description="Preconditions required for application")
    provenance: Optional[Union[OperandProvenance, Dict[str, Any]]] = None
    evidence: Optional[Union[OperandEvidence, Dict[str, Any]]] = None
    status: Optional[StrictStr] = Field(default=None, description="Promotion status")
    half_life_runs: Optional[StrictInt] = Field(default=None, description="Remaining decay half-life in runs")
    replay_evidence_hash: Optional[StrictStr] = Field(default=None, description="SHA256 of replay verification receipt")
    authority_effect: Optional[StrictStr] = Field(default="None", description="AuthorityEffect marker; must be None")


class OperandRegistry(OperadBaseModel):
    """Registry of atomic prompt and strategy operands."""
    schema_version: StrictStr = Field(default="1.0.0", description="Schema version")
    authority_effect: StrictStr = Field(default="None", description="Must strictly be 'None'")
    operands: List[Operand] = Field(description="List of registered operands")


# ---------------------------------------------------------------------------
# 5. Evidence Trace Models (evidence_trace.json)
# ---------------------------------------------------------------------------

class EvidenceTraceEntry(OperadBaseModel):
    """Evidence observation tracking Lyapunov potential Phi before and after skill execution."""
    skill_id: StrictStr = Field(description="Skill that was executed")
    run_id: StrictStr = Field(description="Execution run or experiment identifier")
    phi_before: Union[StrictFloat, StrictInt] = Field(description="Lyapunov potential before execution")
    phi_after: Union[StrictFloat, StrictInt] = Field(description="Lyapunov potential after execution")
    timestamp: StrictStr = Field(description="ISO 8601 execution timestamp")

    @property
    def is_contractive(self) -> bool:
        """Whether the transition strictly decreased the potential."""
        return self.phi_after < self.phi_before


class EvidenceTraceManifest(OperadBaseModel):
    """Log containing evidence trace records."""
    traces: List[EvidenceTraceEntry] = Field(description="Sequential execution trace records")


# ---------------------------------------------------------------------------
# 6. Episode Sink Baseline Models (episode_sink_baseline.json)
# ---------------------------------------------------------------------------

class EpisodeSinkEntry(OperadBaseModel):
    """Historical baseline entry for an execution episode."""
    day: StrictStr = Field(description="Filename of the day log")
    id: StrictStr = Field(description="UUID of the episode")
    missing: List[StrictStr] = Field(default_factory=list, description="Missing required fields in historical log")
    unknown: List[StrictStr] = Field(default_factory=list, description="Unrecognized fields")
    misfiled_day: StrictBool = Field(default=False, description="Whether timestamp date deviated from filename date")


class EpisodeSinkBaseline(OperadBaseModel):
    """Recorded baseline for episode sink historical anomaly tracking."""
    schema_: StrictStr = Field(alias="schema", description="Schema identifier")
    authority_effect: StrictStr = Field(default="None", description="AuthorityEffect marker; must be 'None'")
    recorded: StrictStr = Field(description="Date recorded")
    why: StrictStr = Field(description="Purpose of the baseline")
    entries: List[EpisodeSinkEntry] = Field(description="Baseline records")


# ---------------------------------------------------------------------------
# 7. Capability Catalog Models (capability_catalog.v1.json)
# ---------------------------------------------------------------------------

class PackageResource(OperadBaseModel):
    """A file asset bundled with a skill package."""
    byte_length: StrictInt = Field(ge=0, description="Byte length")
    path: StrictStr = Field(description="Workspace-relative path")
    sha256: StrictStr = Field(description="SHA256 hex digest")


class ExecutorInfo(OperadBaseModel):
    """Execution runtime binding for a skill."""
    host_executor_id: Optional[StrictStr] = None
    implementation_digest: Optional[StrictStr] = None
    state: StrictStr = Field(default="UNBOUND", description="Binding state")


class CatalogSkill(OperadBaseModel):
    """Fully resolved skill record in the capability catalog."""
    skill_id: StrictStr
    name: StrictStr
    description: StrictStr
    arity: StrictInt = Field(ge=0)
    source_colours: List[StrictStr]
    target_colour: StrictStr
    families: List[StrictStr] = Field(default_factory=list)
    invocation: StrictStr = Field(default="discipline")
    invocation_explicit: StrictBool = Field(default=False)
    entrypoint_state: StrictStr = Field(default="TRACKED_CANONICAL")
    authority_effect: StrictStr = Field(default="none")
    residual_effect: Optional[StrictStr] = None
    equivariant: Optional[StrictBool] = None
    agent_scope: Optional[List[StrictStr]] = Field(default_factory=list)
    declared_dependencies: Optional[List[StrictStr]] = Field(default_factory=list)
    declared_triggers: Optional[List[StrictStr]] = Field(default_factory=list)
    source_path: Optional[StrictStr] = None
    source_digest: Optional[StrictStr] = None
    package_resources: Optional[List[PackageResource]] = Field(default_factory=list)
    executor: Optional[Union[ExecutorInfo, Dict[str, Any]]] = None


class CatalogAgent(OperadBaseModel):
    """Fully resolved agent record in the capability catalog."""
    agent_id: StrictStr
    name: StrictStr
    description: StrictStr
    model: StrictStr
    source_path: StrictStr
    source_digest: StrictStr
    license_digest: StrictStr
    licensed_skill_ids: List[StrictStr] = Field(default_factory=list)
    licensed_colour_ids: List[StrictStr] = Field(default_factory=list)
    tools: List[StrictStr] = Field(default_factory=list)
    standalone: StrictBool = Field(default=True)
    entrypoint_state: StrictStr = Field(default="TRACKED_CANONICAL")
    authority_effect: StrictStr = Field(default="none")


class CapabilityCatalog(OperadBaseModel):
    """Complete sealed capability catalog of the agent/skill operad estate."""
    schema_version: StrictStr = Field(description="Schema version string")
    authority_effect: StrictStr = Field(default="none")
    inventory_kind: StrictStr = Field(default="canonical_git_estate")
    catalog_digest: StrictStr = Field(description="SHA256 seal digest over the catalog")
    skills: List[CatalogSkill] = Field(description="All compiled skills")
    agents: List[CatalogAgent] = Field(description="All compiled agents")


# ---------------------------------------------------------------------------
# Rebuild models to resolve forward references
# ---------------------------------------------------------------------------

OperadOperation.model_rebuild()
OperadIdentityOperation.model_rebuild()
OperadSignature.model_rebuild()
Composition.model_rebuild()
EvidenceGate.model_rebuild()
SynthesizedMetaSkill.model_rebuild()
CompositionMatrix.model_rebuild()
AgentCapabilitySlice.model_rebuild()
AgentCapabilitySlicesManifest.model_rebuild()
ObstructionSignature.model_rebuild()
OperandProvenance.model_rebuild()
OperandEvidence.model_rebuild()
Operand.model_rebuild()
OperandRegistry.model_rebuild()
EvidenceTraceEntry.model_rebuild()
EvidenceTraceManifest.model_rebuild()
EpisodeSinkEntry.model_rebuild()
EpisodeSinkBaseline.model_rebuild()
PackageResource.model_rebuild()
ExecutorInfo.model_rebuild()
CatalogSkill.model_rebuild()
CatalogAgent.model_rebuild()
CapabilityCatalog.model_rebuild()


# ---------------------------------------------------------------------------
# Convenience Union and Loader Functions
# ---------------------------------------------------------------------------

OperadDocument = Union[
    OperadSignature,
    CompositionMatrix,
    AgentCapabilitySlicesManifest,
    OperandRegistry,
    EpisodeSinkBaseline,
    CapabilityCatalog,
    List[EvidenceTraceEntry],
]


def load_operad_file(path: Union[str, Path]) -> OperadDocument:
    """Parse and validate any operad JSON document into its corresponding Pydantic model."""
    file_path = Path(path)
    raw = json.loads(file_path.read_text(encoding="utf-8"))

    if isinstance(raw, list):
        return [EvidenceTraceEntry.model_validate(entry) for entry in raw]

    if isinstance(raw, dict):
        if "colours" in raw and "operations" in raw:
            return OperadSignature.model_validate(raw)
        if "compositions" in raw:
            return CompositionMatrix.model_validate(raw)
        if "agents" in raw and "skills" not in raw and "catalog_digest" not in raw:
            return AgentCapabilitySlicesManifest.model_validate(raw)
        if "operands" in raw:
            return OperandRegistry.model_validate(raw)
        if "entries" in raw and ("schema" in raw or "recorded" in raw):
            return EpisodeSinkBaseline.model_validate(raw)
        if "catalog_digest" in raw or ("skills" in raw and "agents" in raw):
            return CapabilityCatalog.model_validate(raw)

    raise ValueError(f"Unable to resolve operad model type for {file_path.name}")
