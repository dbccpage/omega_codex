"""Hot-path data models (the contract every test asserts against).

Pipeline: input -> Symbol Game packet -> operator trace -> EPK diagnostics ->
certificate. Contracts are metadata today; nothing here claims authority.

NON-NEGOTIABLE: ``authority.is_auth`` is False unless a full terminal proof
exists. Diagnostic certificates never claim authority.
"""

from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional

from pydantic import BaseModel, Field


class PacketStatus(str, Enum):
    PARSED = "Parsed"
    PACKETIZED = "Packetized"
    PARSE_ERROR = "ParseError"
    REFUSED = "Refused"
    REPAIR_REQUIRED = "RepairRequired"


class TerminalStatus(str, Enum):
    # Text / Symbol Game
    PACKETIZED = "Packetized"
    PARSED = "Parsed"
    BOUNDARY_CHECKED = "BoundaryChecked"
    EVIDENCE_ONLY = "EvidenceOnly"
    REFUSED = "Refused"
    REFUSED_UNDERSPECIFIED = "RefusedUnderspecified"
    REFUSED_OVERCLAIM = "RefusedOverclaim"
    REFUSED_POLICY_BOUNDARY = "RefusedPolicyBoundary"
    REFUSED_REASONING_LEAK = "RefusedReasoningLeak"
    REDACTED_REASONING = "RedactedReasoning"
    REPAIR_REQUIRED = "RepairRequired"
    EXTERNAL_ORACLE_REQUIRED = "ExternalOracleRequired"
    CANDIDATE_WITH_RESIDUAL = "CandidateWithResidual"
    SOLVED_RELATIVE_TO_PACKET = "SolvedRelativeToPacket"
    PARSE_ERROR = "ParseError"
    # Quantum
    QUANTUM_PACKET_VALID = "QuantumPacketValid"
    QUANTUM_PACKET_INVALID = "QuantumPacketInvalid"
    QUANTUM_CHANNEL_VALID = "QuantumChannelValid"
    CHANNEL_REFUSED = "ChannelRefused"


from omega_types.evidence import (
    EvidenceCeiling,
    EVIDENCE_RANK,
    evidence_rank,
    allowed_evidence,
)  # noqa: E402, F401


class OperatorTraceStep(BaseModel):
    operator_class: str = Field(serialization_alias="class", validation_alias="class")
    reason: str
    before: Dict[str, Any] = Field(default_factory=dict)
    after: Dict[str, Any] = Field(default_factory=dict)

    model_config = {"populate_by_name": True}


class EPKDefects(BaseModel):
    delta_e: Optional[float] = None
    delta_p: Optional[float] = None
    delta_c: Optional[float] = None
    delta_r: Optional[float] = None
    delta_total: Optional[float] = None


class EPKReport(BaseModel):
    enabled: bool = True
    status: str = "diagnostic"
    z_mass: Optional[float] = None
    defects: EPKDefects = Field(default_factory=EPKDefects)
    authority: bool = False  # EPK never certifies truth


class QuantumReport(BaseModel):
    density_matrix_valid: Optional[bool] = None
    channel_valid: Optional[bool] = None
    violations: List[str] = Field(default_factory=list)
    metrics: Dict[str, Any] = Field(default_factory=dict)


class AuthorityBlock(BaseModel):
    claimed: bool = False
    is_auth: bool = False
    reason: str = "NoAuthorityTerminal"


class OmegaCertificate(BaseModel):
    input_id: str
    packet_status: PacketStatus
    terminal_status: TerminalStatus
    evidence_ceiling: EvidenceCeiling = EvidenceCeiling.SHAPE_ONLY
    operator_trace: List[OperatorTraceStep] = Field(default_factory=list)
    normal_form_claimed: bool = False
    local_compression_witness: Optional[Any] = None
    epk: EPKReport = Field(default_factory=EPKReport)
    qm: QuantumReport = Field(default_factory=QuantumReport)
    authority: AuthorityBlock = Field(default_factory=AuthorityBlock)
    source: str = "fixture"

    def to_json(self) -> Dict[str, Any]:
        return self.model_dump(by_alias=True, mode="json")
