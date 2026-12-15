//! Trap diagnostics (search telemetry).
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward shaping
//! - generator bias
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapDiagnostic {
    pub dominant_trap: crate::obstruction_engine::types::epistemic_sieve::TrapDetector,

    /// Frequency of trap occurrence (diagnostic only)
    pub frequency: f64,

    /// Average round index where failure occurs
    pub average_round_of_failure: f64,

    /// Depth of lineage before trap
    pub lineage_span: u32,

    /// Accumulated cost (diagnostic only)
    pub cost_burden: f64,

    /// Detector history (signal only)
    pub detector_profile: Vec<crate::obstruction_engine::types::epistemic_sieve::TrapDetector>,

    /// Sample evidence strings
    pub evidence_samples: Vec<String>,
}

#[deprecated(note = "Use TrapDiagnostic; diagnostics only.")]
pub type TrapSignature = TrapDiagnostic;
