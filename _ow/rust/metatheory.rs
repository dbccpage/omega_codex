// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l100__metatheory.rs bytes=4322 sha256=f362bb8754cfbf010acc532471e3613aa86a87d6db52b15830a734df1c53e483
//! --- yaml
//! title: l100_metatheory
//! file_name: l100_metatheory.rs
//! file_location: omega_core/src/ascent/lambdas/l100_metatheory.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! absorbed_components:
//!   - computational_topos.rs
//!
//! content_hash: 05403d3c886cb990fb1650a66c726bcbf7d97e532e39e3c731ed675e5bb8ea43
//! version: 1
//! ---
//! # ComputationalToposFunctor
//!
//! Domain-specific functor for computational systems. Detects CAP theorem
//! violations when consistency + availability + partition_tolerance > 2.0.
//!
//! Replaces ~50 legacy CS engines (cap_theorem_*, church_turing_*,
//! p_vs_np_*, halting_*).

use crate::omega_engine::omega_engine_topos::TopologicalObstruction;

/// CAP theorem upper bound: no distributed system can simultaneously
/// guarantee all three properties beyond this combined score.
const CAP_BOUND: f64 = 2.0;

/// Domain state for computational topos evaluation.
pub struct ComputationalToposState {
    /// Consistency guarantee (0.0..=1.0).
    pub consistency: f64,
    /// Availability guarantee (0.0..=1.0).
    pub availability: f64,
    /// Partition tolerance guarantee (0.0..=1.0).
    pub partition_tolerance: f64,
}

/// Functor that evaluates topological obstructions in distributed systems.
///
/// A tear occurs when `consistency + availability + partition_tolerance > 2.0`
/// (CAP theorem violation). The tear magnitude equals the excess over the bound.
pub struct ComputationalToposFunctor;

impl TopologicalObstruction for ComputationalToposFunctor {
    type DomainState = ComputationalToposState;

    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64 {
        let sum = state.consistency.max(0.0)
            + state.availability.max(0.0)
            + state.partition_tolerance.max(0.0);
        if sum <= CAP_BOUND {
            0.0
        } else {
            (sum - CAP_BOUND).max(0.0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_cap_no_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 1.0,
            availability: 1.0,
            partition_tolerance: 0.0,
        };
        // sum = 2.0, exactly at bound
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }

    #[test]
    fn cap_violation_produces_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.9,
            availability: 0.9,
            partition_tolerance: 0.9,
        };
        let tear = functor.evaluate_obstruction(&state);
        // sum = 2.7, excess = 0.7
        assert!((tear - 0.7).abs() < 1e-10);
    }

    #[test]
    fn boundary_at_exactly_two() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.8,
            availability: 0.7,
            partition_tolerance: 0.5,
        };
        // sum = 2.0
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }

    #[test]
    fn tear_magnitude_proportional_to_excess() {
        let functor = ComputationalToposFunctor;
        let small = ComputationalToposState {
            consistency: 0.8,
            availability: 0.8,
            partition_tolerance: 0.5,
        };
        let large = ComputationalToposState {
            consistency: 1.0,
            availability: 1.0,
            partition_tolerance: 1.0,
        };
        let tear_small = functor.evaluate_obstruction(&small);
        let tear_large = functor.evaluate_obstruction(&large);
        // small: 2.1 - 2.0 = 0.1; large: 3.0 - 2.0 = 1.0
        assert!((tear_small - 0.1).abs() < 1e-10);
        assert!((tear_large - 1.0).abs() < 1e-10);
        assert!(tear_large > tear_small);
    }

    #[test]
    fn all_zeros_no_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.0,
            availability: 0.0,
            partition_tolerance: 0.0,
        };
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l100__metatheory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__metatheory.rs bytes=2864 sha256=46629a0fb3cec1107905eb41d9570a3359c584c8d190d6f088ca0c1ceb74ec7b

use crate::omega_engine::omega_engine_topos::TopologicalObstruction;

const CAP_BOUND: f64 = 2.0;

pub struct ComputationalToposState {
    pub consistency: f64,
    pub availability: f64,
    pub partition_tolerance: f64,
}

pub struct ComputationalToposFunctor;

impl TopologicalObstruction for ComputationalToposFunctor {
    type DomainState = ComputationalToposState;

    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64 {
        let sum = state.consistency.max(0.0)
            + state.availability.max(0.0)
            + state.partition_tolerance.max(0.0);
        if sum <= CAP_BOUND {
            0.0
        } else {
            (sum - CAP_BOUND).max(0.0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_cap_no_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 1.0,
            availability: 1.0,
            partition_tolerance: 0.0,
        };
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }

    #[test]
    fn cap_violation_produces_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.9,
            availability: 0.9,
            partition_tolerance: 0.9,
        };
        let tear = functor.evaluate_obstruction(&state);
        assert!((tear - 0.7).abs() < 1e-10);
    }

    #[test]
    fn boundary_at_exactly_two() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.8,
            availability: 0.7,
            partition_tolerance: 0.5,
        };
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }

    #[test]
    fn tear_magnitude_proportional_to_excess() {
        let functor = ComputationalToposFunctor;
        let small = ComputationalToposState {
            consistency: 0.8,
            availability: 0.8,
            partition_tolerance: 0.5,
        };
        let large = ComputationalToposState {
            consistency: 1.0,
            availability: 1.0,
            partition_tolerance: 1.0,
        };
        let tear_small = functor.evaluate_obstruction(&small);
        let tear_large = functor.evaluate_obstruction(&large);
        assert!((tear_small - 0.1).abs() < 1e-10);
        assert!((tear_large - 1.0).abs() < 1e-10);
        assert!(tear_large > tear_small);
    }

    #[test]
    fn all_zeros_no_tear() {
        let functor = ComputationalToposFunctor;
        let state = ComputationalToposState {
            consistency: 0.0,
            availability: 0.0,
            partition_tolerance: 0.0,
        };
        assert_eq!(functor.evaluate_obstruction(&state), 0.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__metatheory.rs
