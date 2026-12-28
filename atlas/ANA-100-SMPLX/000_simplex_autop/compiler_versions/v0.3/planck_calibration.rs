//! --- yaml
//! title: planck_calibration
//! file_name: planck_calibration.rs
//! file_location: omega_core/src/compiler/planck_calibration.rs
//! ---
//! Upgrade 13: Planck Unified Calibration [Paper 028]
//!
//! Standardizes the Omega Core's Total Cost heuristics into a unified causal-quantum-metric framework.
//! Treats disparate hardware compilation boundaries as equivalent manifestations of the unified ℓ¹ Action functional.

use crate::compiler::egraph::ENode;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ActionCost {
    pub hbar: f64, // Quantum Coherence Defect / Magic State Burden
    pub c: f64,    // Concurrency Race Limit / Synchronization Overhead
    pub g: f64,    // Structural Burden / General Topological Mass
}

impl ActionCost {
    /// Vectorized action sum over the topological basis (hbar, c, G)
    pub fn combine(&self, other: &ActionCost) -> ActionCost {
        ActionCost {
            hbar: self.hbar + other.hbar,
            c: self.c + other.c,
            g: self.g + other.g,
        }
    }

    /// Evaluates Pareto dominance. This program dominates another if it is
    /// equal or better in all dimensions, and strictly better in at least one.
    pub fn dominates(&self, other: &ActionCost) -> bool {
        let leq = self.hbar <= other.hbar && self.c <= other.c && self.g <= other.g;
        let strictly_better = self.hbar < other.hbar || self.c < other.c || self.g < other.g;
        leq && strictly_better
    }

    /// Extractor reduction when forcing a scalar fallback for legacy interfaces.
    pub fn scalar_l1(&self) -> f64 {
        self.hbar + self.c + self.g
    }
}

pub struct PlanckUnifiedCalibration;

impl PlanckUnifiedCalibration {
    pub fn vector_action_baseline(
        coherence_defect_hbar: f64,
        concurrency_race_c: f64,
        structural_burden_g: f64,
    ) -> ActionCost {
        // Physical limits natively stored orthogonally over the causal-quantum-metric presheaf
        ActionCost {
            hbar: coherence_defect_hbar,
            c: concurrency_race_c,
            g: structural_burden_g,
        }
    }

    /// Legacy support: Computes the Dimensionless ℓ¹ Action functional scalar
    pub fn unified_action_heuristic(
        coherence_defect_hbar: f64,
        concurrency_race_c: f64,
        structural_burden_g: f64,
    ) -> f64 {
        Self::vector_action_baseline(
            coherence_defect_hbar,
            concurrency_race_c,
            structural_burden_g,
        )
        .scalar_l1()
    }

    /// Instead of a scalar, this now extracts a 3D geometry action cost vector representing
    /// the topological costs (hbar, c, g) across the compiler's structural basis.
    pub fn planck_action_vector(node: &ENode) -> ActionCost {
        // Here we map innate AST instructions directly to the causal-quantum basis dimensions
        let mut base_cost = ActionCost {
            hbar: 0.0,
            c: 0.0,
            g: 0.0,
        };

        match node.op.as_str() {
            "topological_braid" | "braid" => {
                base_cost.g = 1.5;
            }
            "tensor" | "swap" => {
                base_cost.c = 0.8;
            } // Parallelism bonus, maps entirely to 'c'
            "morphism" | "T" => {
                base_cost.hbar = 10.0;
            } // Quantum magic state burden
            _ => {
                base_cost.g = 2.0;
            } // Default topological structural mass
        }

        // Arity penalty structural tax
        base_cost.g += 0.1 * (node.children.len() as f64);

        base_cost
    }

    /// Legacy fall-back for standard scalar Dijkstra extraction
    pub fn planck_action_cost(node: &ENode) -> f64 {
        Self::planck_action_vector(node).scalar_l1()
    }
}
