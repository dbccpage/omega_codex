# ruff: noqa: F401
"""omega_mvp -- the diagnostic hot path.

input -> Symbol Game packet -> operator trace -> EPK diagnostics -> certificate.
Contracts are metadata here; no certificate claims authority unless a full
terminal proof exists.
"""

from .models import (
    AuthorityBlock,
    EPKDefects,
    EPKReport,
    EvidenceCeiling,
    OmegaCertificate,
    OperatorTraceStep,
    PacketStatus,
    QuantumReport,
    TerminalStatus,
    EVIDENCE_RANK,
    evidence_rank,
    allowed_evidence,
)
from .fidelity import (
    Seed,
    Packet,
    fidelity,
    FIDELITY_NOT_CLAIMED,
)
from omega_terminalizers.terminal import (
    Terminal,
    TerminalOutcome,
    ValidatorReport,
    normalize_terminal,
    terminalize_substatus,
    repair_on_contradiction,
    SUBSTATUS_TO_TERMINAL,
)
from .backends import (
    Proposal,
    ProposalBackend,
    StaticFixtureBackend,
    GroqBackend,
    OllamaBackend,
    CerebrasBackend,
    ClaudeFileBackend,
)
from .symbol_game import packetize, PacketResult
from omega_engines.quantum.quantum import validate_density, validate_channel
from omega_epk.epk import PathTrace, compute_epk, clean_composition, hidden_failure
from .operators import propose_operators, trace_classes
from omega_pipelines.epk_pipeline import (
    certify_text,
    certify_density,
    certify_channel,
    certify_epk,
)
from omega_terminalizers.public import public_certificate, PUBLIC_TERMINAL_LABELS

__all__ = [
    "AuthorityBlock",
    "EPKDefects",
    "EPKReport",
    "EvidenceCeiling",
    "OmegaCertificate",
    "OperatorTraceStep",
    "PacketStatus",
    "QuantumReport",
    "TerminalStatus",
    "Proposal",
    "ProposalBackend",
    "StaticFixtureBackend",
    "GroqBackend",
    "OllamaBackend",
    "CerebrasBackend",
    "ClaudeFileBackend",
    "packetize",
    "PacketResult",
    "validate_density",
    "validate_channel",
    "PathTrace",
    "compute_epk",
    "clean_composition",
    "hidden_failure",
    "propose_operators",
    "trace_classes",
    "certify_text",
    "certify_density",
    "certify_channel",
    "certify_epk",
    "public_certificate",
    "PUBLIC_TERMINAL_LABELS",
    "EVIDENCE_RANK",
    "evidence_rank",
    "allowed_evidence",
    "Seed",
    "Packet",
    "fidelity",
    "FIDELITY_NOT_CLAIMED",
    "Terminal",
    "TerminalOutcome",
    "ValidatorReport",
    "normalize_terminal",
    "terminalize_substatus",
    "repair_on_contradiction",
    "SUBSTATUS_TO_TERMINAL",
]
