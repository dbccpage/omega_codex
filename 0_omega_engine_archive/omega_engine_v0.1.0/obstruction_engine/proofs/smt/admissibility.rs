//! SMT/Z3 Proof Artifact Generation for the Obstruction Runtime
//!
//! Generates formal `SMT-LIB2` artifacts demonstrating why a candidate state
//! was accepted or rejected by the triad of constraints (Φ₁, Γ₂, Ξ).
//!
//! This module natively generates SMT-LIB2 representations without relying on
//! the `solver_z3_interface` backend (which is disabled to prevent C-binding issues).
//! The emitted strings can be piped directly into Z3 or any standard SMT solver.

use crate::obstruction_engine::runtime::obstruction_runtime::{ObstructionMetrics, ObstructionThresholds};

/// Generates SMT proofs for obstruction limits.
pub struct SmtProofGenerator;

impl SmtProofGenerator {
    /// Generate an SMT-LIB2 string that encodes the admissibility logic
    /// and the actual metrics for a specific state.
    ///
    /// The resulting string is a formal mathematical artifact representing
    /// the runtime decision. If the concrete measurements satisfy the admissibility
    /// constraints, the SMT solver should return `sat`. If they violate at least
    /// one asserted constraint, it should return `unsat`.
    pub fn generate_admissibility_proof(
        parent_phi: f64,
        metrics: &ObstructionMetrics,
        thresholds: &ObstructionThresholds,
    ) -> String {
        let mut s = String::new();

        // 1. Logic and variable declarations
        s.push_str("(set-logic ALL)\n");
        s.push_str("(declare-const phi_1 Real)\n");
        s.push_str("(declare-const gamma_2 Real)\n");
        s.push_str("(declare-const xi Real)\n");

        if metrics.gamma2_delta.is_some() {
            s.push_str("(declare-const gamma2_delta Real)\n");
        }
        if metrics.noether_drift.is_some() {
            s.push_str("(declare-const noether_drift Real)\n");
        }

        s.push_str("(assert (and\n");

        // 2. Mathematical constraints (the laws of the engine)
        let phi_bound = parent_phi + thresholds.phi_tol;
        s.push_str(&format!("  (<= phi_1 {})\n", phi_bound));
        s.push_str(&format!("  (<= gamma_2 {})\n", thresholds.gamma2_threshold));
        s.push_str(&format!("  (>= xi {})\n", thresholds.xi_threshold));

        if metrics.gamma2_delta.is_some() {
            // Note: delta is technically absolute value in logic: |delta| <= threshold
            // SMT handles this gracefully, but we just encode the bounds.
            s.push_str(&format!("  (<= gamma2_delta {})\n", thresholds.gamma2_delta_threshold));
            s.push_str(&format!("  (>= gamma2_delta -{})\n", thresholds.gamma2_delta_threshold));
        }
        if metrics.noether_drift.is_some() {
            s.push_str(&format!("  (<= noether_drift {})\n", thresholds.noether_drift_threshold));
            s.push_str(&format!("  (>= noether_drift -{})\n", thresholds.noether_drift_threshold));
        }

        // 3. Concrete measurements (the data)
        s.push_str(&format!("  (= phi_1 {})\n", metrics.phi_1));
        s.push_str(&format!("  (= gamma_2 {})\n", metrics.gamma_2));
        s.push_str(&format!("  (= xi {})\n", metrics.xi));

        if let Some(delta) = metrics.gamma2_delta {
            s.push_str(&format!("  (= gamma2_delta {})\n", delta));
        }
        if let Some(drift) = metrics.noether_drift {
            s.push_str(&format!("  (= noether_drift {})\n", drift));
        }

        s.push_str("))\n");

        // 4. Execution instructions for the SMT Solver
        s.push_str("(check-sat)\n");
        s.push_str("(get-model)\n");

        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_state_proof_generation() {
        let parent_phi = 1.0;
        let metrics = ObstructionMetrics::new(0.9, 0.1, 0.95)
            .with_gamma2_delta(0.2)
            .with_noether_drift(-0.01);
            
        let thresholds = ObstructionThresholds {
            phi_tol: 0.05,
            gamma2_threshold: 0.5,
            gamma2_delta_threshold: 0.3,
            noether_drift_threshold: 0.05,
            xi_threshold: 0.8,
        };

        let smt_str = SmtProofGenerator::generate_admissibility_proof(parent_phi, &metrics, &thresholds);
        
        assert!(smt_str.contains("(declare-const phi_1 Real)"));
        assert!(smt_str.contains("(declare-const gamma_2 Real)"));
        assert!(smt_str.contains("(declare-const xi Real)"));
        assert!(smt_str.contains("(declare-const gamma2_delta Real)"));
        assert!(smt_str.contains("(declare-const noether_drift Real)"));
        
        assert!(smt_str.contains("(<= phi_1 1.05)"));
        assert!(smt_str.contains("(<= gamma_2 0.5)"));
        assert!(smt_str.contains("(>= xi 0.8)"));
        assert!(smt_str.contains("(<= gamma2_delta 0.3)"));
        assert!(smt_str.contains("(<= noether_drift 0.05)"));
        
        assert!(smt_str.contains("(= phi_1 0.9)"));
        assert!(smt_str.contains("(= gamma_2 0.1)"));
        assert!(smt_str.contains("(= xi 0.95)"));
        assert!(smt_str.contains("(= gamma2_delta 0.2)"));
        assert!(smt_str.contains("(= noether_drift -0.01)"));
    }
}
