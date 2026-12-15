//! Γ₂ Instability Evaluator.
//!
//! Classifies Hamiltonian flow states based on Γ₂ metrics:
//!   - **Stable**: balanced kinetic-potential exchange, low Noether drift
//!   - **Oscillatory**: energy concentrated in one mode or rapid imbalance change
//!   - **NoetherViolation**: conserved quantity drift exceeds tolerance
//!
//! This is an EVALUATOR. It classifies but does not compute, orchestrate,
//! or trigger actions.

use crate::obstruction_engine::solvers::solver_hamiltonian_graph_flow::Gamma2Metrics;

/// Γ₂ evaluator verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Gamma2Verdict {
    /// Balanced kinetic-potential exchange.
    Stable,
    /// Energy concentrated in one mode or rapidly changing imbalance.
    Oscillatory,
    /// Conserved quantity drift exceeds tolerance.
    NoetherViolation,
    /// Metric components are NaN or infinite.
    InvalidMetric,
}

#[derive(Debug, Clone)]
pub struct Gamma2EvaluationConfig {
    pub gamma2_threshold: f64,
    pub gamma2_delta_threshold: f64,
    pub noether_drift_threshold: f64,
}

/// Evaluate Γ₂ metrics against thresholds.
///
/// Classification priority (checked in order):
/// 1. Noether drift > threshold → `NoetherViolation` (symmetry broken)
/// 2. Γ₂ > threshold OR ΔΓ₂ > threshold → `Oscillatory` (unstable)
/// 3. Otherwise → `Stable`
pub fn evaluate_gamma2(
    metrics: &Gamma2Metrics,
    config: &Gamma2EvaluationConfig,
) -> Gamma2Verdict {
    if !metrics.gamma2.is_finite()
        || metrics.gamma2_delta.is_some_and(|d| !d.is_finite())
        || metrics.noether_drift.is_some_and(|d| !d.is_finite())
    {
        return Gamma2Verdict::InvalidMetric;
    }

    // Priority 1: Noether symmetry violation
    if metrics
        .noether_drift
        .is_some_and(|d| d > config.noether_drift_threshold)
    {
        return Gamma2Verdict::NoetherViolation;
    }

    // Priority 2: oscillatory instability
    if metrics.gamma2 > config.gamma2_threshold
        || metrics
            .gamma2_delta
            .is_some_and(|d| d > config.gamma2_delta_threshold)
    {
        return Gamma2Verdict::Oscillatory;
    }

    Gamma2Verdict::Stable
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::solvers::solver_hamiltonian_graph_flow::compute_gamma2;

    fn default_config() -> Gamma2EvaluationConfig {
        Gamma2EvaluationConfig {
            gamma2_threshold: 0.5,
            gamma2_delta_threshold: 0.3,
            noether_drift_threshold: 0.1,
        }
    }

    #[test]
    fn evaluate_gamma2_stable() {
        let m = compute_gamma2(5.0, 5.0, 1.0, Some(0.01), Some(1.0), 1e-12);
        let v = evaluate_gamma2(&m, &default_config());
        assert_eq!(v, Gamma2Verdict::Stable);
    }

    #[test]
    fn evaluate_gamma2_oscillatory() {
        let m = compute_gamma2(10.0, 0.0, 0.0, None, None, 1e-12);
        let v = evaluate_gamma2(&m, &default_config());
        assert_eq!(v, Gamma2Verdict::Oscillatory);
    }

    #[test]
    fn evaluate_gamma2_noether_violation() {
        let m = compute_gamma2(5.0, 5.0, 2.0, None, Some(1.0), 1e-12);
        let v = evaluate_gamma2(&m, &default_config());
        assert_eq!(v, Gamma2Verdict::NoetherViolation);
    }

    #[test]
    fn evaluate_gamma2_delta_triggers_oscillatory() {
        let config = default_config();
        
        // Γ₂ is low but ΔΓ₂ is high
        let m = compute_gamma2(5.0, 4.5, 0.0, Some(0.0), None, 1e-12);
        // gamma2 ≈ 0.05, delta ≈ 0.05 — both below threshold
        let v = evaluate_gamma2(&m, &config);
        assert_eq!(v, Gamma2Verdict::Stable);

        // Now with a big previous Γ₂ jump
        let m2 = compute_gamma2(5.0, 4.5, 0.0, Some(0.9), None, 1e-12);
        let v2 = evaluate_gamma2(&m2, &config);
        assert_eq!(v2, Gamma2Verdict::Oscillatory);
    }
    
    #[test]
    fn evaluate_gamma2_invalid_metric() {
        let m = compute_gamma2(f64::NAN, 5.0, 1.0, Some(0.01), Some(1.0), 1e-12);
        let v = evaluate_gamma2(&m, &default_config());
        assert_eq!(v, Gamma2Verdict::InvalidMetric);
    }
}
