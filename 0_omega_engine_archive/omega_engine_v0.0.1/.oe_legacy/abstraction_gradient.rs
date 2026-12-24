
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
