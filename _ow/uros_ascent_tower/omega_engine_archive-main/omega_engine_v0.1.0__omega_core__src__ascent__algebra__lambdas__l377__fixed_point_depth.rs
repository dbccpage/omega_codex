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
