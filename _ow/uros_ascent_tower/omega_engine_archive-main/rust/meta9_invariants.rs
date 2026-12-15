use serde::{Deserialize, Serialize};

/// META-LEVEL ANNOTATIONS ONLY.
/// MUST NOT influence control flow, evaluation, or search.
/// NOT part of algebraic reasoning (Φ₁ / Ξ system).

/// The pure invariants that define the structural bounds of the system.
/// No logic. No decisions. Just what is true.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Meta9Invariant {
    Coherence,
    BoundedComplexity,
    StabilityUnderExtension,
    CrossDomainConsistency,
    HumanLegibility,
    NoInfiniteRegress,
}

/// A pure container for active invariants applied at a specific topological level.
pub struct ActiveInvariants {
    pub bounds: Vec<Meta9Invariant>,
}
