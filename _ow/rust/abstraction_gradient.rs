// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l352__abstraction_gradient.rs bytes=3763 sha256=eef31a3786e3901276bbea26759771c66a728071773b57ab6aa456fa19dd7fb4
//! L352 — Abstraction Gradient
//!
//! **Operator:** `∇H(α)` — the gradient of entropy with respect to abstraction level.
//!
//! As we abstract (coarsen, quotient, forget), information is lost. The
//! abstraction gradient measures *how fast* this loss occurs. A steep
//! gradient indicates a phase transition in understanding — a critical
//! abstraction level where structure suddenly collapses.
//!
//! ```text
//! ∇H = (H(α + δ) - H(α)) / δ
//!
//! |∇H| ≤ 1.0  → Pass  (smooth abstraction)
//! |∇H| ≤ 3.0  → Warn  (approaching phase transition)
//! |∇H| >  3.0  → Halt  (catastrophic information collapse)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

/// Entropy measurements at successive abstraction levels.
#[derive(Debug, Clone)]
pub struct AbstractionProfile {
    /// Pairs of (abstraction_level, entropy) sorted by level.
    pub levels: Vec<(f64, f64)>,
}

/// Result of the abstraction gradient analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AbstractionVerdict {
    /// Maximum absolute gradient observed.
    pub max_gradient: f64,
    /// Mean absolute gradient.
    pub mean_gradient: f64,
    /// Abstraction level where maximum gradient occurs.
    pub critical_level: f64,
    /// Number of phase transitions detected (|∇H| > 3.0).
    pub phase_transitions: usize,
    pub verdict: GovernanceVerdict,
}

/// Judge the smoothness of an abstraction hierarchy.
pub fn judge_abstraction_gradient(profile: &AbstractionProfile) -> AbstractionVerdict {
    if profile.levels.len() < 2 {
        return AbstractionVerdict {
            max_gradient: 0.0,
            mean_gradient: 0.0,
            critical_level: 0.0,
            phase_transitions: 0,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut max_grad = 0.0f64;
    let mut critical_level = 0.0f64;
    let mut grad_sum = 0.0f64;
    let mut phase_transitions = 0usize;

    for w in profile.levels.windows(2) {
        let (a0, h0) = w[0];
        let (a1, h1) = w[1];
        let da = (a1 - a0).abs();
        if da < 1e-15 {
            continue;
        }
        let grad = ((h1 - h0) / da).abs();
        grad_sum += grad;
        if grad > max_grad {
            max_grad = grad;
            critical_level = (a0 + a1) / 2.0;
        }
        if grad > 3.0 {
            phase_transitions += 1;
        }
    }

    let n = (profile.levels.len() - 1).max(1);
    let mean_gradient = grad_sum / n as f64;

    let verdict = if max_grad <= 1.0 {
        GovernanceVerdict::Pass
    } else if max_grad <= 3.0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AbstractionVerdict {
        max_gradient: max_grad,
        mean_gradient,
        critical_level,
        phase_transitions,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_smooth_abstraction() {
        let p = AbstractionProfile {
            levels: vec![(0.0, 10.0), (1.0, 9.5), (2.0, 9.0), (3.0, 8.5)],
        };
        let v = judge_abstraction_gradient(&p);
        assert!((v.max_gradient - 0.5).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_phase_transition_halts() {
        let p = AbstractionProfile {
            levels: vec![(0.0, 10.0), (1.0, 9.8), (2.0, 2.0), (3.0, 1.5)],
        };
        let v = judge_abstraction_gradient(&p);
        assert!(v.max_gradient > 3.0);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert!(v.phase_transitions >= 1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l352__abstraction_gradient.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__abstraction_gradient.rs bytes=2668 sha256=068f4a751bb32435af03590cf1800ba63d90ebcb908ee1b7e8460c163b12b292

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AbstractionProfile {
    pub levels: Vec<(f64, f64)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AbstractionVerdict {
    pub max_gradient: f64,
    pub mean_gradient: f64,
    pub critical_level: f64,
    pub phase_transitions: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_abstraction_gradient(profile: &AbstractionProfile) -> AbstractionVerdict {
    if profile.levels.len() < 2 {
        return AbstractionVerdict {
            max_gradient: 0.0,
            mean_gradient: 0.0,
            critical_level: 0.0,
            phase_transitions: 0,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut max_grad = 0.0f64;
    let mut critical_level = 0.0f64;
    let mut grad_sum = 0.0f64;
    let mut phase_transitions = 0usize;

    for w in profile.levels.windows(2) {
        let (a0, h0) = w[0];
        let (a1, h1) = w[1];
        let da = (a1 - a0).abs();
        if da < 1e-15 {
            continue;
        }
        let grad = ((h1 - h0) / da).abs();
        grad_sum += grad;
        if grad > max_grad {
            max_grad = grad;
            critical_level = (a0 + a1) / 2.0;
        }
        if grad > 3.0 {
            phase_transitions += 1;
        }
    }

    let n = (profile.levels.len() - 1).max(1);
    let mean_gradient = grad_sum / n as f64;

    let verdict = if max_grad <= 1.0 {
        GovernanceVerdict::Pass
    } else if max_grad <= 3.0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AbstractionVerdict {
        max_gradient: max_grad,
        mean_gradient,
        critical_level,
        phase_transitions,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_smooth_abstraction() {
        let p = AbstractionProfile {
            levels: vec![(0.0, 10.0), (1.0, 9.5), (2.0, 9.0), (3.0, 8.5)],
        };
        let v = judge_abstraction_gradient(&p);
        assert!((v.max_gradient - 0.5).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_phase_transition_halts() {
        let p = AbstractionProfile {
            levels: vec![(0.0, 10.0), (1.0, 9.8), (2.0, 2.0), (3.0, 1.5)],
        };
        let v = judge_abstraction_gradient(&p);
        assert!(v.max_gradient > 3.0);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert!(v.phase_transitions >= 1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__abstraction_gradient.rs
