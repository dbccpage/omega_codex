"""Consolidated Pydantic v2 definitions for ``atlas/ANA-008-DDC/docs``.

Aggregates every wire struct, packet contract, workflow lane, EADC coordinate,
and exact-type guard declared across ``atlas/ANA-008-DDC/docs/`` into one
strict Pydantic v2 module without modifying any source document.

AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum
from typing import Any, Literal

from pydantic import BaseModel, ConfigDict, Field, field_validator

STRICT_MODEL_CONFIG = ConfigDict(extra="forbid", frozen=True, strict=True)
OPEN_JSON_MODEL_CONFIG = ConfigDict(extra="forbid", frozen=True)

PAPER000C_CLAIM_PACKET_EVIDENCE_ID = "PAPER000C-CLAIM-PACKET-AUTHORITY-BOUNDARY"
HEX64_PATTERN = r"^[0-9a-f]{64}$"


# ---------------------------------------------------------------------------
# Enums & Core Taxonomy
# ---------------------------------------------------------------------------


class DdcLetter(str, Enum):
    """Canonical 8-letter DDC alphabet in spine order (omega_types::ddc_op::DdcOp)."""

    E = "E"
    R = "R"
    C = "C"
    I = "I"
    LIFT = "Λ"
    D = "D"
    M = "M"
    T = "T"


class DdcOpName(str, Enum):
    """Canonical variant names corresponding to DdcLetter."""

    EXACT_REPAIR = "ExactRepair"
    RESIDUAL_PROJECTION = "ResidualProjection"
    CONTEXT_EXPOSURE = "ContextExposure"
    INTEGRATION = "Integration"
    LIFT = "Lift"
    DESCENT = "Descent"
    REFUSAL = "Refusal"
    TERMINALIZE = "Terminalize"


class DdcDialect(str, Enum):
    """Versioned DDC letter-algebra dialects from ddc_packets.DDCTapeDFA."""

    LEGACY_V1 = "legacy-v1"
    OEARS_V1 = "oears-v1"
    EXPERIMENTAL_Z_V1 = "experimental-z-v1"


class DiagnosticClass(str, Enum):
    EXACT_REPAIR = "ExactRepair"
    CLOSED_RESIDUAL = "ClosedResidual"
    ACTIVE_CLOSURE_FAILURE = "ActiveClosureFailure"


class RoutingTerminal(str, Enum):
    CHECK_PASSED = "CheckPassed"
    RESIDUAL_TERMINAL = "ResidualTerminal"
    REQUIRES_LIFT = "RequiresLift"
    REFUSAL = "Refusal"


class ExtensionStatus(str, Enum):
    NOT_EVALUATED = "NotEvaluated"
    LICENSED = "Licensed"
    REFUSED = "Refused"
    CLOSED = "Closed"


class WorkflowHostState(str, Enum):
    """Trusted host states from omega_dda_agent_workflow_packet.md."""

    PROMOTION_READY = "PromotionReady"
    PAUSED = "Paused"
    REFUSED = "Refused"
    ORACLE_NEEDED = "OracleNeeded"


class DdcEadcCoordinates(BaseModel):
    """Atlas coordinates from docs/eadc.yaml."""

    model_config = STRICT_MODEL_CONFIG

    schema_name: Literal["ddc.eadc.v1"] = Field(default="ddc.eadc.v1", alias="schema")
    paper_key: str = "finite_obstruction_calculus/021_discrete_deformation_calculus"
    source_id: str = "SRC-FOC-021"
    eadc: str = "EA:000.000.000"
    role: str = "deformation_theory"
    lifecycle: str = "consolidated"
    home: str = "omega_engine_atlas/coda_atlas/omega_engine_discrete_deformation_calculus"
    legacy_ids: tuple[str, ...] = ("oe_010_dda_trace_calculus", "OE-010")


# ---------------------------------------------------------------------------
# Four-Axis Separation
# ---------------------------------------------------------------------------


class FourAxisState(BaseModel):
    """Enforces DiagnosticClass != RoutingTerminal != ExtensionStatus != AuthorityStatus."""

    model_config = STRICT_MODEL_CONFIG

    diagnostic_class: DiagnosticClass
    routing_terminal: RoutingTerminal
    extension_status: ExtensionStatus = ExtensionStatus.NOT_EVALUATED
    authority_effect: Literal["None"] = "None"


# ---------------------------------------------------------------------------
# Tape Wire Contracts (ddc_tape_*_wire.contract.yaml & verify outcome)
# ---------------------------------------------------------------------------


class DdcTapeStateWire(BaseModel):
    """Mirrors urn:omega:packet:symbol_game:ddc_tape_state_wire:v1.0.0."""

    model_config = STRICT_MODEL_CONFIG

    carrier: Any
    residual: list[bool] | list[Any]
    phi: int
    gamma: int
    adequate: bool


class DdcTapeWitnessWire(BaseModel):
    """Mirrors urn:omega:packet:symbol_game:ddc_tape_witness_wire:v1.0.0."""

    model_config = STRICT_MODEL_CONFIG

    receipt: bool
    loss_ledger: bool
    lift_licence: bool
    reason: str | None = None


class DdcTapeStepWire(BaseModel):
    """Mirrors urn:omega:packet:symbol_game:ddc_tape_step_wire:v1.0.0."""

    model_config = STRICT_MODEL_CONFIG

    letter: DdcLetter
    after: DdcTapeStateWire
    witness: DdcTapeWitnessWire | None = None


class DdcVerifyTapeOutcomeV1(BaseModel):
    """Mirrors urn:omega:packet:symbol_game:ddc_verify_tape_outcome_v1:v1.0.0."""

    model_config = STRICT_MODEL_CONFIG

    lawful: bool
    receipt_head: str | None = None
    letters: list[DdcLetter] = Field(default_factory=list)
    final_control: str
    halted_at: int | None = None
    violations: list[str] = Field(default_factory=list)
    authority_effect: Literal["None"] = "None"


# ---------------------------------------------------------------------------
# DDC Packet Taxonomy (ddc_packets.py & contracts_dda_packets_v1_0_0)
# ---------------------------------------------------------------------------


class ProposalEnvelope(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    proposal_id: str = Field(min_length=1)
    family_id: str = Field(min_length=1)
    carrier_manifest_sha256: str = Field(pattern=HEX64_PATTERN)
    payload_sha256: str = Field(pattern=HEX64_PATTERN)
    ephemeral_payload_ref: str = Field(min_length=1)
    declared_dependencies: tuple[str, ...] = ()
    protected_boundaries: tuple[str, ...] = ()
    od_depth: str | None = None
    authority_effect: Literal["None"] = "None"


class CochainComplexData(BaseModel):
    model_config = OPEN_JSON_MODEL_CONFIG

    c0_nodes: list[str]
    d0_edges: list[tuple[str, str]]
    c1_values: dict[str, float]
    d1_zero_rel_satisfied: bool = True
    weighted_l1_norm: float = 0.0

    @field_validator("d1_zero_rel_satisfied")
    @classmethod
    def _strict_bool(cls, value: Any) -> bool:
        if type(value) is not bool:
            raise ValueError("d1_zero_rel_satisfied must be a strict bool")
        return value


class ObstructionDescentPacket(BaseModel):
    model_config = OPEN_JSON_MODEL_CONFIG

    odp_id: str = Field(min_length=1)
    complex_data: CochainComplexData
    observer_profile: str = Field(min_length=1)
    norm_config: str = "L1_WEIGHTED"
    authority_effect: Literal["None"] = "None"


class FidelityPacket(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    proposal_envelope: ProposalEnvelope
    family_verifier_id: str = Field(min_length=1)
    shape_check_passed: bool
    semantic_check_passed: bool
    fidelity_report: str
    authority_effect: Literal["None"] = "None"


class CandidatePacket(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    candidate_id: str = Field(min_length=1)
    claim_ref: str = Field(min_length=1)
    payload_sha256: str = Field(pattern=HEX64_PATTERN)
    authority_effect: Literal["None"] = "None"


class DeclarationPacket(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    declaration_id: str = Field(min_length=1)
    carrier_id: str = Field(min_length=1)
    declared_letter: DdcLetter
    scope_terms: tuple[str, ...] = ()
    authority_effect: Literal["None"] = "None"


class AdmissionDecision(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    admitted: bool
    reason_code: str | None = None
    authority_effect: Literal["None"] = "None"


class LossEntry(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    coordinate_id: str = Field(min_length=1)
    dropped_value: str = Field(min_length=1)
    abs_loss: str = Field(min_length=1)


class LossLedger(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    ledger_id: str = Field(min_length=1)
    entries: tuple[LossEntry, ...] = ()
    total_loss_l1: str = Field(min_length=1)
    authority_effect: Literal["None"] = "None"


class StepReceipt(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    operation: DdcLetter
    step_index: int = Field(ge=0)
    status: str = Field(min_length=1)
    step_sha256: str = Field(pattern=HEX64_PATTERN)
    authority_effect: Literal["None"] = "None"


class TerminalReceipt(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    operation: Literal[DdcLetter.T] = DdcLetter.T
    terminal_code: str = Field(min_length=1)
    total_steps: int = Field(ge=0)
    final_phi1: str = Field(min_length=1)
    final_gamma2: str = Field(min_length=1)
    tape_hash: str = Field(pattern=HEX64_PATTERN)
    step_sha256: str = Field(pattern=HEX64_PATTERN)
    authority_effect: Literal["None"] = "None"


class DdaStepPacketV2(BaseModel):
    """Mirrors urn:omega:packet:dda_step:v2.0.0."""

    model_config = STRICT_MODEL_CONFIG

    contract_id: Literal["urn:omega:packet:dda_step:v2.0.0"] = "urn:omega:packet:dda_step:v2.0.0"
    letter: DdcLetter
    before_class: DiagnosticClass
    after_class: DiagnosticClass
    carrier_before_sha256: str = Field(pattern=HEX64_PATTERN)
    carrier_after_sha256: str = Field(pattern=HEX64_PATTERN)
    evidence_ceiling: Literal["ShapeOnly"] = "ShapeOnly"
    authority_effect: Literal["None"] = "None"


class CanContinueInput(BaseModel):
    """9-way strict-boolean continuation input (DDC-T-06)."""

    model_config = STRICT_MODEL_CONFIG

    carrier_valid: bool
    detector_adequate: bool
    closure_zero: bool
    budget_available: bool
    witness_present: bool
    licence_valid: bool
    no_refusal_active: bool
    not_terminalized: bool
    scope_bounded: bool


class CanContinueResult(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    can_continue: bool
    blocking_conjuncts: tuple[str, ...] = ()
    authority_effect: Literal["None"] = "None"


class IntakeTraceRecord(BaseModel):
    model_config = STRICT_MODEL_CONFIG

    record_id: str = Field(min_length=1)
    entered_ddc_trace: bool
    refusal_code: str | None = None
    authority_effect: Literal["None"] = "None"


# ---------------------------------------------------------------------------
# Workflow & Contract Metadata Models
# ---------------------------------------------------------------------------


class OmegaDdaAgentWorkflowPacketV1(BaseModel):
    """Mirrors docs/omega_dda_agent_workflow_packet.md (v1 admits E, R, I, M, T)."""

    model_config = STRICT_MODEL_CONFIG

    packet_id: Literal["omega_dda_agent_workflow"] = "omega_dda_agent_workflow"
    schema_name: Literal["omega.agent_work.v1"] = Field(
        default="omega.agent_work.v1", alias="schema"
    )
    active_ops: tuple[DdcLetter, ...] = (
        DdcLetter.E,
        DdcLetter.R,
        DdcLetter.I,
        DdcLetter.M,
        DdcLetter.T,
    )
    unlicensed_ops: tuple[DdcLetter, ...] = (
        DdcLetter.C,
        DdcLetter.D,
        DdcLetter.LIFT,
    )
    packet_refs: tuple[str, ...] = ()
    host_state: WorkflowHostState = WorkflowHostState.PAUSED
    authority_effect: Literal["None"] = "None"


class Paper000cClaimPacketBoundary(BaseModel):
    """Mirrors docs/paper000c_claim_packet_evidence.md."""

    model_config = STRICT_MODEL_CONFIG

    evidence_id: Literal["PAPER000C-CLAIM-PACKET-AUTHORITY-BOUNDARY"] = (
        PAPER000C_CLAIM_PACKET_EVIDENCE_ID
    )
    descends_to_primitive: bool
    authoritative_terminal_status: bool
    authority_effect: Literal["None"] = "None"

    @property
    def has_authority(self) -> bool:
        return self.descends_to_primitive and self.authoritative_terminal_status


class DiscreteDeformationAlgebraContractMeta(BaseModel):
    """Metadata summary of docs/discrete_deformation_algebra.contract.yaml (v1.13.0)."""

    model_config = STRICT_MODEL_CONFIG

    contract_id: Literal[
        "urn:omega:rust:omega_discrete_deformation_algebra:discrete_deformation_algebra:v1.13.0"
    ] = "urn:omega:rust:omega_discrete_deformation_algebra:discrete_deformation_algebra:v1.13.0"
    crate: Literal["omega_wdp"] = "omega_wdp"
    exactness_mode: Literal["bounded_i64_checked"] = "bounded_i64_checked"
    approximate_modes_allowed: Literal[False] = False
    overflow_behavior: Literal["typed_refusal"] = "typed_refusal"
    lean_obligation_count: int = 45
    authority_effect: Literal["fact_only"] = "fact_only"
    customer_claim_allowed: Literal[False] = False


# ---------------------------------------------------------------------------
# Exact-Type Separation Guards (Optimization-Safe; No Python assert)
# ---------------------------------------------------------------------------


class DDCPacketTypeError(TypeError):
    """Bounded exact-type admission refusal (safe under python -O)."""

    code = "DDC_PACKET_TYPE_MISMATCH"
    authority_effect = "None"

    def __init__(self, role: str) -> None:
        self.role = role
        super().__init__(f"{self.code}:{role}")


def require_proposal_envelope(value: Any) -> ProposalEnvelope:
    if type(value) is not ProposalEnvelope:
        raise DDCPacketTypeError("proposal")
    return value


def assert_packet_type_separation(pe: Any, fp: Any, odp: Any) -> None:
    """Enforce exact distinct types for ProposalEnvelope, FidelityPacket, and ObstructionDescentPacket."""
    require_proposal_envelope(pe)
    if type(fp) is not FidelityPacket:
        raise DDCPacketTypeError("fidelity")
    if type(odp) is not ObstructionDescentPacket:
        raise DDCPacketTypeError("obstruction")


__all__ = [
    "PAPER000C_CLAIM_PACKET_EVIDENCE_ID",
    "AdmissionDecision",
    "CanContinueInput",
    "CanContinueResult",
    "CandidatePacket",
    "CochainComplexData",
    "DDCPacketTypeError",
    "DdaStepPacketV2",
    "DdcDialect",
    "DdcEadcCoordinates",
    "DdcLetter",
    "DdcOpName",
    "DdcTapeStateWire",
    "DdcTapeStepWire",
    "DdcTapeWitnessWire",
    "DdcVerifyTapeOutcomeV1",
    "DeclarationPacket",
    "DiagnosticClass",
    "DiscreteDeformationAlgebraContractMeta",
    "ExtensionStatus",
    "FidelityPacket",
    "FourAxisState",
    "IntakeTraceRecord",
    "LossEntry",
    "LossLedger",
    "ObstructionDescentPacket",
    "OmegaDdaAgentWorkflowPacketV1",
    "Paper000cClaimPacketBoundary",
    "ProposalEnvelope",
    "RoutingTerminal",
    "StepReceipt",
    "TerminalReceipt",
    "WorkflowHostState",
    "assert_packet_type_separation",
    "require_proposal_envelope",
]

