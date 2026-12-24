"""omega_types package root.

Exposes core typed boundary structures.
"""

from .refusal import (
    Refusal as Refusal,
    Result as Result,
    bind as bind,
    pipeline as pipeline,
)
from .packets import (
    Seed as Seed,
    Packet as Packet,
    LocalEvidence as LocalEvidence,
    BoundaryEvidence as BoundaryEvidence,
    PacketFamily as PacketFamily,
    DescentPacket as DescentPacket,
)
from .terminal import (
    Terminal,
    AuthorityTerminal,
    StructureDerived,
    LiftRequired,
    RefusedFormalism,
    Terminalizer,
)
from .evidence import (
    EvidenceLevel as EvidenceLevel,
    EvidenceCeiling as EvidenceCeiling,
    assert_no_ceiling_raise as assert_no_ceiling_raise,
    EvidenceScope as EvidenceScope,
)
from .primitive_difference import PrimitiveDifference, PrimitiveDifferenceJudgment
from .witness import (
    IdentityWitness,
    CriticalContextWitness,
    ExactTrichotomyWitness,
    SurvivorTrichotomyWitness,
    OpenTrichotomyWitness,
    TrichotomyWitness,
)
from .residual import ResidualDefect, ResidualToleranceGate
from .quotient import CongruenceCoreQuotient

__all__ = [
    "Refusal",
    "Result",
    "bind",
    "pipeline",
    "Seed",
    "Packet",
    "LocalEvidence",
    "BoundaryEvidence",
    "PacketFamily",
    "DescentPacket",
    "Terminal",
    "AuthorityTerminal",
    "StructureDerived",
    "LiftRequired",
    "RefusedFormalism",
    "Terminalizer",
    "EvidenceLevel",
    "EvidenceCeiling",
    "assert_no_ceiling_raise",
    "EvidenceScope",
    "PrimitiveDifference",
    "PrimitiveDifferenceJudgment",
    "IdentityWitness",
    "CriticalContextWitness",
    "ExactTrichotomyWitness",
    "SurvivorTrichotomyWitness",
    "OpenTrichotomyWitness",
    "TrichotomyWitness",
    "ResidualDefect",
    "ResidualToleranceGate",
    "CongruenceCoreQuotient",
]
