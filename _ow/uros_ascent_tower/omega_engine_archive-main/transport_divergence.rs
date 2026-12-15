//! Transport divergence diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//! - search heuristics
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

#[derive(Debug, Clone, PartialEq)]
pub struct TransportDivergenceDiagnostic {
    l1_cost: f64,
    stranded_positive: Vec<String>,
    stranded_negative: Vec<String>,
}

impl TransportDivergenceDiagnostic {
    pub fn new(
        l1_cost: f64,
        stranded_positive: Vec<String>,
        stranded_negative: Vec<String>,
    ) -> Self {
        Self {
            l1_cost,
            stranded_positive,
            stranded_negative,
        }
    }

    /// Diagnostic magnitude only.
    pub fn l1_cost_observable(&self) -> f64 {
        self.l1_cost
    }

    pub fn stranded_positive(&self) -> &[String] {
        &self.stranded_positive
    }

    pub fn stranded_negative(&self) -> &[String] {
        &self.stranded_negative
    }
}

#[deprecated(note = "Use TransportDivergenceDiagnostic; diagnostics only.")]
pub type TransportDivergence = TransportDivergenceDiagnostic;
