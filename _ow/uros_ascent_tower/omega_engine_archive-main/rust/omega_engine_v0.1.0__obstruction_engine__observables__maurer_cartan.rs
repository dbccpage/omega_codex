//! Maurer–Cartan diagnostics.
//!
//! Diagnostic only.
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//! - search heuristics
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MaurerCartanDiagnostic {
    pub obstruction: f64,
    pub delta_alpha: f64,
    pub bracket_term: f64,
}

impl MaurerCartanDiagnostic {
    pub fn from_delta_and_self_interaction(delta_alpha: f64, self_interaction: f64) -> Self {
        Self {
            obstruction: (delta_alpha + 0.5 * self_interaction).abs(),
            delta_alpha,
            bracket_term: self_interaction,
        }
    }

    pub fn from_local_residuals(residuals: &[f64]) -> Self {
        let obstruction: f64 = residuals.iter().map(|r| r.abs()).sum();

        Self {
            obstruction,
            delta_alpha: 0.0,
            bracket_term: 0.0,
        }
    }

    /// Diagnostic magnitude only.
    pub fn norm_observable(&self) -> f64 {
        self.obstruction
    }

    /// Diagnostic decomposition.
    pub fn contribution_split(&self) -> (f64, f64) {
        let total = self.delta_alpha.abs() + (0.5 * self.bracket_term).abs();

        if total > 1e-15 {
            (
                self.delta_alpha.abs() / total,
                (0.5 * self.bracket_term).abs() / total,
            )
        } else {
            (0.0, 0.0)
        }
    }
}

#[deprecated(note = "Use MaurerCartanDiagnostic; diagnostics only.")]
pub type MaurerCartan = MaurerCartanDiagnostic;
