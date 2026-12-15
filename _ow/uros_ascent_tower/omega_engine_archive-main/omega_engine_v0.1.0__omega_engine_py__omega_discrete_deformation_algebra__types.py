"""Four-axis runtime enums and DDA alphabet (monograph + terminal_status_registry)."""

from __future__ import annotations

import enum
from dataclasses import dataclass
from typing import Optional


class DiagnosticClass(str, enum.Enum):
    ExactClass = "ExactClass"
    ClosedResidual = "ClosedResidual"
    ActiveClosureFailure = "ActiveClosureFailure"
    DetectorInadequate = "DetectorInadequate"
    NotComputed = "NotComputed"


class RoutingTerminal(str, enum.Enum):
    ShapeChecked = "ShapeChecked"
    CheckPassed = "CheckPassed"
    Repair = "Repair"
    Refusal = "Refusal"
    OracleNeeded = "OracleNeeded"
    NoRule = "NoRule"
    BudgetUnknown = "BudgetUnknown"
    RequiresLift = "RequiresLift"


class ExtensionStatus(str, enum.Enum):
    NoExtensionNeeded = "NoExtensionNeeded"
    ExtensionRequested = "ExtensionRequested"
    LicensedLift = "LicensedLift"
    ExtensionRefused = "ExtensionRefused"


class AuthorityStatus(str, enum.Enum):
    NoneStatus = "None"
    ContractScopedOnly = "ContractScopedOnly"
    ExternalHumanPromotionRequired = "ExternalHumanPromotionRequired"


class DdaLetter(str, enum.Enum):
    E = "E"  # Exact Repair
    R = "R"  # Residual Projection
    C = "C"  # Context Exposure
    I = "I"  # Integration
    LAMBDA = "Λ"  # Structural Lift
    D = "D"  # Descent
    M = "M"  # Typed Refusal
    T = "T"  # Terminalization


class CohomologicalStatus(str, enum.Enum):
    """Φ₁/Γ₂ trichotomy (monograph § terminalizer)."""

    ExactRepair = "ExactRepair"
    ClosedSurvivor = "ClosedSurvivor"  # StabilizedSurvivor
    ActiveClosureFailure = "ActiveClosureFailure"  # OpenObstruction


@dataclass(frozen=True)
class DdaStepReceipt:
    step_id: str
    letter: DdaLetter
    input_state_hash: str
    output_state_hash: str
    carrier_hash: str
    diagnostic_before: str
    diagnostic_after: str
    required_witness: str
    witness_hash: str
    refusal_reason: Optional[str] = None
    authority_effect: str = "None"
