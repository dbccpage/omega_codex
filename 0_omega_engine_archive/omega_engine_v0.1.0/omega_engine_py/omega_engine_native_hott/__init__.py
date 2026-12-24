"""Native Omega HoTT encodings (parity with omega_engine_native_hott Rust crate).

Holds PrimitiveDifference, difference packets, tower view, and
authority/refusal terminalization. Contract-aligned pure formers live in
omega_homotopy_type_theory.

AuthorityEffect: None.
"""

from .primitive_difference import (
    PrimitiveDifference,
    QuotientClass,
    PrimitiveDifferenceError,
    ZeroReflexivityFailure,
    ZeroSymmetryFailure,
    ZeroTransitivityFailure,
    DeltaCongruenceFailure,
    PairCongruenceFailure,
    ZeroLawWitness,
    DeltaCongruenceWitness,
    PairDescentWitness,
    PairObstructionWitness,
    LocalGlobalPairObstruction,
    FiniteCarrier,
    ValidatedFiniteCarrier,
    DeltaFactor,
    compute_reps,
)
from .difference import (
    DifferenceTerm,
    ZeroDifferenceCertificate,
    ContextualDifferenceWitness,
)
from .tower import OmegaLayer, HottLayerView, HottTower
from .truncation import (
    TruncationLevel,
    TerminalOutcome,
    AuthorityType,
    RefusalType,
    DependentPacket,
)

__all__ = [
    "PrimitiveDifference",
    "QuotientClass",
    "PrimitiveDifferenceError",
    "ZeroReflexivityFailure",
    "ZeroSymmetryFailure",
    "ZeroTransitivityFailure",
    "DeltaCongruenceFailure",
    "PairCongruenceFailure",
    "ZeroLawWitness",
    "DeltaCongruenceWitness",
    "PairDescentWitness",
    "PairObstructionWitness",
    "LocalGlobalPairObstruction",
    "FiniteCarrier",
    "ValidatedFiniteCarrier",
    "DeltaFactor",
    "compute_reps",
    "DifferenceTerm",
    "ZeroDifferenceCertificate",
    "ContextualDifferenceWitness",
    "OmegaLayer",
    "HottLayerView",
    "HottTower",
    "TruncationLevel",
    "TerminalOutcome",
    "AuthorityType",
    "RefusalType",
    "DependentPacket",
]
