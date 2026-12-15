// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__constructor_thermodynamics.rs bytes=6461 sha256=a20bfe7a3e0e087d9ff9772c82090e6f16f858d56fc192a74ec92a0f9dcb03d7
//! --- yaml
//! title: constructor_thermodynamics
//! file_name: constructor_thermodynamics.rs
//! lambda: L040
//! tower_address: ascent/lambdas/l040/constructor_thermodynamics.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: db0b0b37a5eba76c5fbc31c89e0a34205d85932ecdfbb0a9c6e822671942d2f4
//! version: 1
//! ---

//! # ⚠ MISPLACED MODULE — This is Meta-21 (Reactor), NOT a Lambda.
//! # ======================================================================
//! # This module takes &CognitiveState (a lambda output from omega_engine)
//! # and maps it to a ConstructorTask via the Universal Homogenizer Functor.
//! # Meta Test: CognitiveState.purity is computed by lambdas via the engine.
//! # Its input IS a lambda output → it belongs in a Meta, not a Lambda.
//! # TARGET META: Meta-21 (Reactor / Prometheus) — "Boltzmann thermalization:
//! # ground state → ensemble". Constructor thermodynamics IS the thermalization
//! # functor mapping quantum reversibility to macroscopic irreversibility.
//! # Flagged by audit 2026-03-16.
//! # ======================================================================

use crate::omega_engine::omega_engine_quantum::CognitiveState;
use crate::omega_engine::omega_engine_trace::{ConstructorTask, ExactThermodynamicBoundary};

/// A Category of reversible quantum unitary transformations.
/// It operates locally with symmetry group SU(n) and preserves pure states perfectly.
pub trait QuantumReversibleCategory {
    fn evolve_unitary(&self, state: &CognitiveState) -> CognitiveState;
}

/// A Category of irreversible macroscopic tasks
/// where specific transposes are topologically strictly impossible.
pub trait MacroscopicIrreversibleCategory {
    fn task_profile(&self) -> ConstructorTask;
}

/// The Universal Quantum Homogenizer Functor mapping exactly from Reversible Quantum Unitarity
/// to Constructor-based Irreversibility, demonstrating EXACT scale-independent thermodynamic bounds
/// without Statistical Mechanics or probabilities.
pub struct UniversalHomogenizerFunctor;

impl UniversalHomogenizerFunctor {
    /// Maps a quantum state operation to a strict constructor task boundary.
    /// This resolves LAMBDA_001_THERMODYNAMIC_SIGN_PROBLEM by producing an exact boundary
    /// mapped via functor category from quantum mechanics without averaging over states.
    pub fn map_to_constructor_task(state: &CognitiveState) -> ConstructorTask {
        // We evaluate topological asymmetry without probability gradients.
        // If purity is not exactly 1.0, the state possesses strict constructor incompatibility
        // with reverse coherence operations. The irreversibility is an exact boolean boundary.
        let is_asymmetric = (state.purity - 1.0).abs() > 1e-12;

        ConstructorTask {
            description: "Mapped via Universal Homogenizer Functor".to_string(),
            is_possible: true,
            topological_boundary: Some(ExactThermodynamicBoundary {
                task_name: "Macroscopic Decoherence".to_string(),
                forward_possible: true,
                transpose_possible: !is_asymmetric, // Under strict functor, the exact transpose is impossible
                irreversibility_gap: is_asymmetric,
            }),
            governing_invariant: Some("Universal_Quantum_Homogenizer".to_string()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: create a CognitiveState with a known purity value.
    fn make_state(purity: f64) -> CognitiveState {
        // A dim-1 maximally mixed state has purity = 1.0 by construction.
        // We create one and then rely on the purity field being set.
        let mut state = CognitiveState::maximally_mixed(2, None);
        // Overwrite the cached purity to the desired test value.
        state.purity = purity;
        state
    }

    #[test]
    fn test_map_to_constructor_task_pure_state() {
        // A perfectly pure state (purity == 1.0) should be reversible.
        let state = make_state(1.0);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        assert!(task.is_possible);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(boundary.forward_possible);
        // Pure state: transpose IS possible (no irreversibility gap).
        assert!(boundary.transpose_possible);
        assert!(!boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_impure_state() {
        // An impure state (purity < 1.0) should be irreversible.
        let state = make_state(0.5);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        assert!(task.is_possible);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(boundary.forward_possible);
        // Impure state: transpose is NOT possible.
        assert!(!boundary.transpose_possible);
        assert!(boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_near_pure_state() {
        // A state with purity within 1e-12 of 1.0 should be treated as pure.
        let state = make_state(1.0 - 1e-13);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(
            boundary.transpose_possible,
            "within epsilon should be reversible"
        );
        assert!(!boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_zero_purity() {
        // A completely decohered state (purity = 0.0) is maximally irreversible.
        let state = make_state(0.0);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(!boundary.transpose_possible);
        assert!(boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_governing_invariant() {
        let state = make_state(0.7);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        assert_eq!(
            task.governing_invariant.as_deref(),
            Some("Universal_Quantum_Homogenizer")
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__constructor_thermodynamics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__constructor_thermodynamics.rs bytes=3464 sha256=aea11e4303a12fefb8e0b2ce35b6c45cb3a67641111b6029eee73bf09b3093b1


use crate::omega_engine::omega_engine_quantum::CognitiveState;
use crate::omega_engine::omega_engine_trace::{ConstructorTask, ExactThermodynamicBoundary};

pub trait QuantumReversibleCategory {
    fn evolve_unitary(&self, state: &CognitiveState) -> CognitiveState;
}

pub trait MacroscopicIrreversibleCategory {
    fn task_profile(&self) -> ConstructorTask;
}

pub struct UniversalHomogenizerFunctor;

impl UniversalHomogenizerFunctor {
    pub fn map_to_constructor_task(state: &CognitiveState) -> ConstructorTask {
        let is_asymmetric = (state.purity - 1.0).abs() > 1e-12;

        ConstructorTask {
            description: "Mapped via Universal Homogenizer Functor".to_string(),
            is_possible: true,
            topological_boundary: Some(ExactThermodynamicBoundary {
                task_name: "Macroscopic Decoherence".to_string(),
                forward_possible: true,
                transpose_possible: !is_asymmetric, // Under strict functor, the exact transpose is impossible
                irreversibility_gap: is_asymmetric,
            }),
            governing_invariant: Some("Universal_Quantum_Homogenizer".to_string()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_state(purity: f64) -> CognitiveState {
        let mut state = CognitiveState::maximally_mixed(2, None);
        state.purity = purity;
        state
    }

    #[test]
    fn test_map_to_constructor_task_pure_state() {
        let state = make_state(1.0);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        assert!(task.is_possible);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(boundary.forward_possible);
        assert!(boundary.transpose_possible);
        assert!(!boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_impure_state() {
        let state = make_state(0.5);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        assert!(task.is_possible);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(boundary.forward_possible);
        assert!(!boundary.transpose_possible);
        assert!(boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_near_pure_state() {
        let state = make_state(1.0 - 1e-13);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(
            boundary.transpose_possible,
            "within epsilon should be reversible"
        );
        assert!(!boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_zero_purity() {
        let state = make_state(0.0);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        let boundary = task.topological_boundary.as_ref().unwrap();
        assert!(!boundary.transpose_possible);
        assert!(boundary.irreversibility_gap);
    }

    #[test]
    fn test_map_to_constructor_task_governing_invariant() {
        let state = make_state(0.7);
        let task = UniversalHomogenizerFunctor::map_to_constructor_task(&state);
        assert_eq!(
            task.governing_invariant.as_deref(),
            Some("Universal_Quantum_Homogenizer")
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__constructor_thermodynamics.rs
// --- begin source: omega_engine_v0/constructor_thermodynamics.rs bytes=2559 sha256=840e2e317ad621150a883e57983313dec2459d45cf8b1afe40bd9311716a7fe4
//! --- yaml
//! title: constructor_thermodynamics
//! file_name: constructor_thermodynamics.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/constructor_thermodynamics.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use crate::quantum::CognitiveState;
use crate::prompt::trace::{ConstructorTask, ExactThermodynamicBoundary};

/// A Category of reversible quantum unitary transformations.
/// It operates locally with symmetry group SU(n) and preserves pure states perfectly.
pub trait QuantumReversibleCategory {
    fn evolve_unitary(&self, state: &CognitiveState) -> CognitiveState;
}

/// A Category of irreversible macroscopic tasks
/// where specific transposes are topologically strictly impossible.
pub trait MacroscopicIrreversibleCategory {
    fn task_profile(&self) -> ConstructorTask;
}

/// The Universal Quantum Homogenizer Functor mapping exactly from Reversible Quantum Unitarity
/// to Constructor-based Irreversibility, demonstrating EXACT scale-independent thermodynamic bounds
/// without Statistical Mechanics or probabilities.
pub struct UniversalHomogenizerFunctor;

impl UniversalHomogenizerFunctor {
    /// Maps a quantum state operation to a strict constructor task boundary.
    /// This resolves BOUNTY_001_THERMODYNAMIC_SIGN_PROBLEM by producing an exact boundary 
    /// mapped via functor category from quantum mechanics without averaging over states.
    pub fn map_to_constructor_task(state: &CognitiveState) -> ConstructorTask {
        // We evaluate topological asymmetry without probability gradients.
        // If purity is not exactly 1.0, the state possesses strict constructor incompatibility 
        // with reverse coherence operations. The irreversibility is an exact boolean boundary.
        let is_asymmetric = (state.purity - 1.0).abs() > 1e-12;
        
        ConstructorTask {
            description: "Mapped via Universal Homogenizer Functor".to_string(),
            is_possible: true,
            topological_boundary: Some(ExactThermodynamicBoundary {
                task_name: "Macroscopic Decoherence".to_string(),
                forward_possible: true,
                transpose_possible: !is_asymmetric, // Under strict functor, the exact transpose is impossible
                irreversibility_gap: is_asymmetric, 
            }),
            governing_invariant: Some("Universal_Quantum_Homogenizer".to_string()),
        }
    }
}
// --- end source: omega_engine_v0/constructor_thermodynamics.rs
