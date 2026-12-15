// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l049__discrete_dynamics_bridge.rs bytes=4023 sha256=508437bb7f7ea47b1f18eb49162e0f9e61e2fe3c77c83b8df0796691510d1189
//! --- yaml
//! title: discrete_dynamics_bridge
//! file_name: discrete_dynamics_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/discrete_dynamics_bridge.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: dfef280edd85600f7cb1d13242d77b9382c01b1288fcca6bc1eda0fa96d65f45
//! version: 1
//! ---

//! # The Discrete Dynamics Bridge
//!
//! Connecting Continuous Banach Dynamics $B_1(H)$ to Discrete Structural Topology $\mathbb{Z}_2 (GrVect)$.
//!
//! Because continuous models calculate metrics via operators over a manifold, and
//! static graphs evaluate integer connectivity over finite loops, direct functorial
//! mapping violates dimension limits (Attack 009/016).
//!
//! Instead, we implement "Discrete Exponential Contraction": a discrete analog to continuous
//! Lindbladian or Hamiltonian flow, modeling how localized discrete coefficients stabilize
//! and converge identically to continuous exponential phase mixing.

pub struct DiscreteDynamics;

impl DiscreteDynamics {
    /// Maps a continuous dynamical relaxation rate ($e^{-\gamma t}$) into
    /// a discrete structural phase attenuation over lattice boundaries.
    pub fn exponential_contraction_discrete(
        initial_discrete_divergence: usize,
        markov_step: usize,
        contraction_rate: f64,
    ) -> f64 {
        let initial_val = initial_discrete_divergence as f64;

        // This physically bridges continuous dynamics to lattice boundary evaluations.
        // It models how quickly frustrated cycles ($H^1(G; \mathbb{Z}_2) \ne 0$)
        // "diffuse" phase mismatch across adjacent base nodes per categorical update.
        initial_val * (-contraction_rate * markov_step as f64).exp()
    }

    /// B_1(H) -> Z_2 Projections. Evaluates whether continuous matrix flows have
    /// explicitly breached topological discrete obstruction boundaries.
    pub fn is_structurally_obstructed(
        continuous_energy_gap: f64,
        discrete_lattice_obstruction: f64,
    ) -> bool {
        discrete_lattice_obstruction > continuous_energy_gap
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exponential_contraction_at_step_zero() {
        let result = DiscreteDynamics::exponential_contraction_discrete(10, 0, 0.5);
        assert!(
            (result - 10.0).abs() < 1e-10,
            "At step 0, divergence should remain unchanged"
        );
    }

    #[test]
    fn test_exponential_contraction_decays() {
        let step0 = DiscreteDynamics::exponential_contraction_discrete(100, 0, 0.1);
        let step5 = DiscreteDynamics::exponential_contraction_discrete(100, 5, 0.1);
        let step10 = DiscreteDynamics::exponential_contraction_discrete(100, 10, 0.1);
        assert!(step5 < step0, "Divergence should decay over steps");
        assert!(step10 < step5, "Divergence should continue decaying");
        assert!(step10 > 0.0, "Divergence should remain positive");
    }

    #[test]
    fn test_exponential_contraction_rate_sensitivity() {
        let slow = DiscreteDynamics::exponential_contraction_discrete(100, 5, 0.1);
        let fast = DiscreteDynamics::exponential_contraction_discrete(100, 5, 1.0);
        assert!(
            fast < slow,
            "Higher contraction rate should produce faster decay"
        );
    }

    #[test]
    fn test_is_structurally_obstructed_true() {
        assert!(DiscreteDynamics::is_structurally_obstructed(0.5, 1.0));
    }

    #[test]
    fn test_is_structurally_obstructed_false() {
        assert!(!DiscreteDynamics::is_structurally_obstructed(1.0, 0.5));
    }

    #[test]
    fn test_is_structurally_obstructed_equal_boundary() {
        assert!(
            !DiscreteDynamics::is_structurally_obstructed(1.0, 1.0),
            "Equal values should not be obstructed (strict inequality)"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l049__discrete_dynamics_bridge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__discrete_dynamics_bridge.rs bytes=2393 sha256=b281b89ff34ac8ff217e560e6db7c8fb773c2b75ecffccb164d845e13a858da9


pub struct DiscreteDynamics;

impl DiscreteDynamics {
    pub fn exponential_contraction_discrete(
        initial_discrete_divergence: usize,
        markov_step: usize,
        contraction_rate: f64,
    ) -> f64 {
        let initial_val = initial_discrete_divergence as f64;

        initial_val * (-contraction_rate * markov_step as f64).exp()
    }

    pub fn is_structurally_obstructed(
        continuous_energy_gap: f64,
        discrete_lattice_obstruction: f64,
    ) -> bool {
        discrete_lattice_obstruction > continuous_energy_gap
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exponential_contraction_at_step_zero() {
        let result = DiscreteDynamics::exponential_contraction_discrete(10, 0, 0.5);
        assert!(
            (result - 10.0).abs() < 1e-10,
            "At step 0, divergence should remain unchanged"
        );
    }

    #[test]
    fn test_exponential_contraction_decays() {
        let step0 = DiscreteDynamics::exponential_contraction_discrete(100, 0, 0.1);
        let step5 = DiscreteDynamics::exponential_contraction_discrete(100, 5, 0.1);
        let step10 = DiscreteDynamics::exponential_contraction_discrete(100, 10, 0.1);
        assert!(step5 < step0, "Divergence should decay over steps");
        assert!(step10 < step5, "Divergence should continue decaying");
        assert!(step10 > 0.0, "Divergence should remain positive");
    }

    #[test]
    fn test_exponential_contraction_rate_sensitivity() {
        let slow = DiscreteDynamics::exponential_contraction_discrete(100, 5, 0.1);
        let fast = DiscreteDynamics::exponential_contraction_discrete(100, 5, 1.0);
        assert!(
            fast < slow,
            "Higher contraction rate should produce faster decay"
        );
    }

    #[test]
    fn test_is_structurally_obstructed_true() {
        assert!(DiscreteDynamics::is_structurally_obstructed(0.5, 1.0));
    }

    #[test]
    fn test_is_structurally_obstructed_false() {
        assert!(!DiscreteDynamics::is_structurally_obstructed(1.0, 0.5));
    }

    #[test]
    fn test_is_structurally_obstructed_equal_boundary() {
        assert!(
            !DiscreteDynamics::is_structurally_obstructed(1.0, 1.0),
            "Equal values should not be obstructed (strict inequality)"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__discrete_dynamics_bridge.rs
// --- begin source: omega_engine_v0/discrete_dynamics_bridge.rs bytes=2139 sha256=bdb8a55171f808f729a93acdabc798899181f4c0efbe22fbb057ab7a0ada19a1
//! --- yaml
//! title: discrete_dynamics_bridge
//! file_name: discrete_dynamics_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/discrete_dynamics_bridge.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # The Discrete Dynamics Bridge
//!
//! Connecting Continuous Banach Dynamics $B_1(H)$ to Discrete Structural Topology $\mathbb{Z}_2 (GrVect)$.
//!
//! Because continuous models calculate metrics via operators over a manifold, and 
//! static graphs evaluate integer connectivity over finite loops, direct functorial 
//! mapping violates dimension limits (Attack 009/016).
//!
//! Instead, we implement "Discrete Exponential Contraction": a discrete analog to continuous
//! Lindbladian or Hamiltonian flow, modeling how localized discrete coefficients stabilize 
//! and converge identically to continuous exponential phase mixing.

pub struct DiscreteDynamics;

impl DiscreteDynamics {
    /// Maps a continuous dynamical relaxation rate ($e^{-\gamma t}$) into 
    /// a discrete structural phase attenuation over lattice boundaries.
    pub fn exponential_contraction_discrete(
        initial_discrete_divergence: usize, 
        markov_step: usize, 
        contraction_rate: f64
    ) -> f64 {
        let initial_val = initial_discrete_divergence as f64;
        
        // This physically bridges continuous dynamics to lattice boundary evaluations.
        // It models how quickly frustrated cycles ($H^1(G; \mathbb{Z}_2) \ne 0$)
        // "diffuse" phase mismatch across adjacent base nodes per categorical update.
        initial_val * (-contraction_rate * markov_step as f64).exp()
    }
    
    /// B_1(H) -> Z_2 Projections. Evaluates whether continuous matrix flows have 
    /// explicitly breached topological discrete obstruction boundaries.
    pub fn is_structurally_obstructed(
        continuous_energy_gap: f64,
        discrete_lattice_obstruction: f64
    ) -> bool {
         discrete_lattice_obstruction > continuous_energy_gap
    }
}
// --- end source: omega_engine_v0/discrete_dynamics_bridge.rs
