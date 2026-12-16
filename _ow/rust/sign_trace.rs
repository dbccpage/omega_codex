//! Sign trace diagnostic data.
//!
//! Pure data container.
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use crate::obstruction_engine::algebra::homological::graded_element::Parity;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignTraceData {
    pub accumulated_sign: Parity,
    pub odd_morphism_count: u32,
    pub koszul_flips: u32,
    pub round_signs: Vec<SignSnapshot>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignSnapshot {
    pub step: u32,
    pub sign: Parity,
    pub parity: Parity,
    pub cause: String,
}

/// Diagnostic only: fraction of adjacent sign alternations.
pub fn cancellation_severity_observable(round_signs: &[SignSnapshot]) -> f64 {
    if round_signs.len() < 2 {
        return 0.0;
    }

    let alternations = round_signs
        .windows(2)
        .filter(|w| w[0].sign != w[1].sign)
        .count();

    alternations as f64 / (round_signs.len() - 1) as f64
}

#[deprecated(note = "Use cancellation_severity_observable; diagnostics only.")]
pub fn cancellation_severity(round_signs: &[SignSnapshot]) -> f64 {
    cancellation_severity_observable(round_signs)
}
