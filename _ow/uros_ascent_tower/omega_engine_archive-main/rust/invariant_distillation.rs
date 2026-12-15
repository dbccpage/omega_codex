// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l358__invariant_distillation.rs bytes=3180 sha256=ad78118bdec505ae2cbbe9372f1b09e9c0172e40e228e6469bc71d34245e18c7
//! L358 — Invariant Distillation
//!
//! **Operator:** Noether charge extraction — identifies conserved quantities
//! under a symmetry group action on lambda state.
//!
//! ```text
//! Given symmetry generators {g₁, ..., gₖ} and state transformation T,
//! compute: Q_i = ∂L/∂(∂g_i) (Noether current)
//!
//! If |ΔQ_i| < ε for all i under T → Pass (conservation holds)
//! If some |ΔQ_i| > ε → proportional to violation severity
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct InvariantProfile {
    /// Named conserved charges and their pre/post-transformation values.
    pub charges: Vec<(String, f64, f64)>, // (name, before, after)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InvariantVerdict {
    /// Maximum charge violation.
    pub max_violation: f64,
    /// Mean charge violation.
    pub mean_violation: f64,
    /// Number of conserved quantities.
    pub num_charges: usize,
    /// Number of violated charges.
    pub num_violated: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_invariant_distillation(profile: &InvariantProfile, epsilon: f64) -> InvariantVerdict {
    let n = profile.charges.len();
    if n == 0 {
        return InvariantVerdict {
            max_violation: 0.0,
            mean_violation: 0.0,
            num_charges: 0,
            num_violated: 0,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut max_v = 0.0f64;
    let mut sum_v = 0.0f64;
    let mut violated = 0usize;

    for (_, before, after) in &profile.charges {
        let v = (after - before).abs();
        sum_v += v;
        if v > max_v {
            max_v = v;
        }
        if v > epsilon {
            violated += 1;
        }
    }

    let mean_v = sum_v / n as f64;
    let frac_violated = violated as f64 / n as f64;

    let verdict = if frac_violated == 0.0 {
        GovernanceVerdict::Pass
    } else if frac_violated <= 0.2 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    InvariantVerdict {
        max_violation: max_v,
        mean_violation: mean_v,
        num_charges: n,
        num_violated: violated,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_conservation() {
        let p = InvariantProfile {
            charges: vec![("energy".into(), 10.0, 10.0), ("momentum".into(), 5.0, 5.0)],
        };
        let v = judge_invariant_distillation(&p, 0.01);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert_eq!(v.num_violated, 0);
    }

    #[test]
    fn test_symmetry_breaking() {
        let p = InvariantProfile {
            charges: vec![
                ("energy".into(), 10.0, 10.0),
                ("parity".into(), 1.0, -1.0),
                ("charge".into(), 1.0, -1.0),
            ],
        };
        let v = judge_invariant_distillation(&p, 0.01);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l358__invariant_distillation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__invariant_distillation.rs bytes=2487 sha256=6a5a9f0a8a8b95eebc67ee2c23df6ab39cf84475cb57189050d0fcfb5a0fdf90

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct InvariantProfile {
    pub charges: Vec<(String, f64, f64)>, // (name, before, after)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InvariantVerdict {
    pub max_violation: f64,
    pub mean_violation: f64,
    pub num_charges: usize,
    pub num_violated: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_invariant_distillation(profile: &InvariantProfile, epsilon: f64) -> InvariantVerdict {
    let n = profile.charges.len();
    if n == 0 {
        return InvariantVerdict {
            max_violation: 0.0,
            mean_violation: 0.0,
            num_charges: 0,
            num_violated: 0,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut max_v = 0.0f64;
    let mut sum_v = 0.0f64;
    let mut violated = 0usize;

    for (_, before, after) in &profile.charges {
        let v = (after - before).abs();
        sum_v += v;
        if v > max_v {
            max_v = v;
        }
        if v > epsilon {
            violated += 1;
        }
    }

    let mean_v = sum_v / n as f64;
    let frac_violated = violated as f64 / n as f64;

    let verdict = if frac_violated == 0.0 {
        GovernanceVerdict::Pass
    } else if frac_violated <= 0.2 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    InvariantVerdict {
        max_violation: max_v,
        mean_violation: mean_v,
        num_charges: n,
        num_violated: violated,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_conservation() {
        let p = InvariantProfile {
            charges: vec![("energy".into(), 10.0, 10.0), ("momentum".into(), 5.0, 5.0)],
        };
        let v = judge_invariant_distillation(&p, 0.01);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert_eq!(v.num_violated, 0);
    }

    #[test]
    fn test_symmetry_breaking() {
        let p = InvariantProfile {
            charges: vec![
                ("energy".into(), 10.0, 10.0),
                ("parity".into(), 1.0, -1.0),
                ("charge".into(), 1.0, -1.0),
            ],
        };
        let v = judge_invariant_distillation(&p, 0.01);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__invariant_distillation.rs
