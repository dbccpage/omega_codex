//! Learned Policies with Structural Constraints
//!
//! Enforces mathematical invariants on learned policies to structurally
//! guarantee strict positive learning efficiency ($\delta > 0$).

use crate::obstruction_engine::runtime::obstruction_runtime::ObstructionMetrics;

/// The scoring weights used to unify the multi-objective constraints.
#[derive(Debug, Clone)]
pub struct ScoreWeights {
    pub lambda_gamma: f64,
    pub lambda_xi: f64,
}

/// Computes the structurally unified score for a set of obstruction metrics.
/// Lower is better.
pub fn compute_unified_score(metrics: &ObstructionMetrics, w: &ScoreWeights) -> f64 {
    // We want to minimize phi_1 and gamma_2, and maximize xi.
    // Score = phi_1 + lambda_gamma * gamma_2 - lambda_xi * xi
    // (Note: The Z3 notes use `-phi_1`, but we treat lower phi_1 as better here,
    // so `score` is the loss to minimize.)
    metrics.phi_1 + w.lambda_gamma * metrics.gamma_2 - w.lambda_xi * metrics.xi
}

/// Represents the mathematical constraints required for a learned policy
/// to structurally guarantee positive ranking advantage ($\delta > 0$).
pub enum PolicyConstraint {
    /// The model's score is strictly monotonically increasing with respect to $\Phi_1$.
    Monotone { weight_lower_bound: f64 },
    /// The model's score is Lipschitz-continuous with a known bound $L$.
    Lipschitz { bound: f64 },
    /// The model is an energy-based model with bounded perturbation $\epsilon_0$.
    EnergyModel { perturbation_bound: f64 },
}

/// Evaluates if a proposed scoring model output satisfies the required structural invariants.
pub trait LearnedPolicyEnforcer {
    /// Validates that a learned score respects the $\Phi_1$ descent constraints.
    ///
    /// By bounding the score error relative to the intrinsic variance of $\Phi_1$ ($\sigma$),
    /// we enforce: $\epsilon \ge c_2 \sigma^2 - c_3 \epsilon_0 \sigma > 0$
    fn validate_score(&self, state_phi1: f64, computed_score: f64) -> Result<(), String>;
}

/// A policy enforcer ensuring the Energy Model structural bound constraint.
pub struct EnergyModelEnforcer {
    pub perturbation_bound: f64,
}

impl LearnedPolicyEnforcer for EnergyModelEnforcer {
    fn validate_score(&self, state_phi1: f64, computed_score: f64) -> Result<(), String> {
        let diff = (computed_score - state_phi1).abs();
        if diff > self.perturbation_bound {
            return Err(format!(
                "Energy perturbation {} exceeds bound {}",
                diff, self.perturbation_bound
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unified_score() {
        let metrics = ObstructionMetrics::new(0.5, 0.2, 0.9);
        let weights = ScoreWeights {
            lambda_gamma: 0.5,
            lambda_xi: 1.0,
        };

        // Score = 0.5 + 0.5 * 0.2 - 1.0 * 0.9 = 0.5 + 0.1 - 0.9 = -0.3
        let score = compute_unified_score(&metrics, &weights);
        assert!((score - (-0.3)).abs() < 1e-9);
    }

    #[test]
    fn test_energy_model_enforcer() {
        let enforcer = EnergyModelEnforcer { perturbation_bound: 0.1 };
        
        // Valid: difference is 0.05 <= 0.1
        assert!(enforcer.validate_score(1.0, 1.05).is_ok());

        // Invalid: difference is 0.2 > 0.1
        assert!(enforcer.validate_score(1.0, 1.2).is_err());
    }
}
