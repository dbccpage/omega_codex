//! Topological lift diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologicalLiftDiagnostic {
    pub space_type: TopologicalSpace,
    pub basis_description: String,

    /// Diagnostic only
    pub preserved_properties: Vec<TopologicalProperty>,

    /// Flags are informational only — NOT decision predicates.
    /// MUST NOT be used for acceptance, ranking, or branching.
    pub continuity_flag: bool,
    /// MUST NOT be used for acceptance, ranking, or branching.
    pub homeomorphism_flag: bool,
    /// MUST NOT be used for acceptance, ranking, or branching.
    pub compact_flag: bool,
    /// MUST NOT be used for acceptance, ranking, or branching.
    pub connected_flag: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TopologicalSpace {
    Discrete,
    Indiscrete,
    Metric,
    Normed,
    Hausdorff,
    CompactHausdorff,
    LocallyCompact,
    Connected,
    SimplyConnected,
    Manifold,
    CwComplex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TopologicalProperty {
    T0,
    T1,
    T2,
    T3,
    T4,
    Compact,
    SequentiallyCompact,
    Connected,
    PathConnected,
    SimplyConnected,
    LocallyConnected,
    SecondCountable,
    FirstCountable,
    Metrizable,
}

#[deprecated(note = "Use TopologicalLiftDiagnostic; diagnostics only.")]
pub type TopologicalLiftResult = TopologicalLiftDiagnostic;
