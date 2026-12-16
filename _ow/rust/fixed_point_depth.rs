// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l377__fixed_point_depth.rs bytes=1896 sha256=11965b44c089f0729f9a8af0693189fac34d41989f42b7a21691c19d676c8857
//! L377 — Fixed Point Depth Judge
//!
//! **Operator:** Kleene recursion depth — how many fixed-point iterations to convergence.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct FixedPointProfile {
    /// Number of iterations to reach a fixed point.
    pub iterations: usize,
    /// Maximum allowed iterations.
    pub budget: usize,
    /// Residual distance to fixed point at termination.
    pub residual: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FixedPointVerdict {
    pub converged: bool,
    pub depth_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_fixed_point_depth(profile: &FixedPointProfile) -> FixedPointVerdict {
    let converged = profile.residual < 1e-10;
    let ratio = if profile.budget > 0 {
        profile.iterations as f64 / profile.budget as f64
    } else {
        0.0
    };

    let verdict = if converged && ratio <= 0.5 {
        GovernanceVerdict::Pass
    } else if converged && ratio <= 0.9 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    FixedPointVerdict {
        converged,
        depth_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fast_convergence() {
        let p = FixedPointProfile {
            iterations: 5,
            budget: 100,
            residual: 0.0,
        };
        assert_eq!(judge_fixed_point_depth(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_no_convergence() {
        let p = FixedPointProfile {
            iterations: 100,
            budget: 100,
            residual: 1.0,
        };
        assert_eq!(judge_fixed_point_depth(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l377__fixed_point_depth.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fixed_point_depth.rs bytes=1610 sha256=109b357f45f6948853a7eaf69a6e6610b1b1119f21c8b65e172746620db1e5cf

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct FixedPointProfile {
    pub iterations: usize,
    pub budget: usize,
    pub residual: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FixedPointVerdict {
    pub converged: bool,
    pub depth_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_fixed_point_depth(profile: &FixedPointProfile) -> FixedPointVerdict {
    let converged = profile.residual < 1e-10;
    let ratio = if profile.budget > 0 {
        profile.iterations as f64 / profile.budget as f64
    } else {
        0.0
    };

    let verdict = if converged && ratio <= 0.5 {
        GovernanceVerdict::Pass
    } else if converged && ratio <= 0.9 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    FixedPointVerdict {
        converged,
        depth_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fast_convergence() {
        let p = FixedPointProfile {
            iterations: 5,
            budget: 100,
            residual: 0.0,
        };
        assert_eq!(judge_fixed_point_depth(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_no_convergence() {
        let p = FixedPointProfile {
            iterations: 100,
            budget: 100,
            residual: 1.0,
        };
        assert_eq!(judge_fixed_point_depth(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fixed_point_depth.rs
