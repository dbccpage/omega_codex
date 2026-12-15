//! Descent diagnostics.
//!
//! Signal-only. MUST NOT be used for candidate acceptance,
//! ranking, lift triggering, retry control, or search pruning.
//!
//! Acceptance is governed only by evaluate_candidate_step:
//! Φ₁ decreases OR (Φ₁ unchanged AND Ξ decreases).

pub const PLATEAU_EPS_DIAGNOSTIC: f64 = 1e-8;

/// Raw diagnostic snapshot of Φ₁ magnitude and delta.
/// Variant names are intentionally non-semantic to prevent
/// misuse as control-flow branching labels.
/// MUST NOT be matched for acceptance, escalation, or retry logic.
#[derive(Debug, Clone, PartialEq)]
pub enum DescentPlateauDiagnostic {
    /// Φ₁ magnitude is below epsilon.
    LowMagnitude { phi1: f64 },
    /// Delta between short-window and long-window Φ₁ is below PLATEAU_EPS_DIAGNOSTIC.
    SmallDelta { phi1_short: f64, phi1_long: f64 },
    /// Delta between short-window and long-window Φ₁ exceeds PLATEAU_EPS_DIAGNOSTIC.
    LargeDelta { phi1_short: f64, phi1_long: f64 },
}

pub fn descent_plateau_observable(
    phi1_short: f64,
    phi1_long: f64,
    phi1_eps: f64,
) -> DescentPlateauDiagnostic {
    if phi1_long < phi1_eps {
        return DescentPlateauDiagnostic::LowMagnitude { phi1: phi1_long };
    }

    let delta = (phi1_short - phi1_long).abs();

    if delta < PLATEAU_EPS_DIAGNOSTIC {
        DescentPlateauDiagnostic::SmallDelta {
            phi1_short,
            phi1_long,
        }
    } else {
        DescentPlateauDiagnostic::LargeDelta {
            phi1_short,
            phi1_long,
        }
    }
}

#[deprecated(note = "Use descent_plateau_observable; diagnostics only.")]
pub type ExhaustionStatus = DescentPlateauDiagnostic;
