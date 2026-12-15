// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l049__lyapunov_dynamics.rs bytes=5372 sha256=ebbc62f38d886fd79811ca32ec198a2cb794c9b3ebbadfd5899d309922d717be
//! Lyapunov-controlled dynamics and quantum walk — canonical Tower address.
//!
//! ```text
//! l049: ODE Flow
//!   ├── LyapunovController   — V(ρ) controlled evolution
//!   ├── CRFTensor            — nonlinear control signal
//!   ├── quantum_walk_step    — e^{−iLt} coherent evolution
//!   ├── spectral_evolve      — blended diffusion + walk
//!   └── ControlMode          — Diffuse / Kick / Stabilize / Collapsed
//! ```
//!
//! These are **dynamical systems on D(H)**. The Lyapunov function
//! V(ρ) provides stability guarantees. The quantum walk provides
//! coherent exploration. The CRF provides nonlinear control.
//! They live at l049 because they ARE ODE/dynamical flow.

pub use crate::ascent::lambdas::l097::sbe::crf_tensor::{
    compute_crf_tensor, crf_rotation, lyapunov_value, CRFTensor, ControlMode, LyapunovController,
    LyapunovController as Controller, LyapunovState, LyapunovWeights,
};

pub use crate::ascent::lambdas::l097::sbe::spectral::{quantum_walk_step, spectral_evolve};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::spectral::GraphLaplacian;
    use nalgebra::DMatrix;

    /// Helper: build a simple density matrix (identity / n).
    fn maximally_mixed(n: usize) -> DMatrix<f64> {
        DMatrix::identity(n, n) / n as f64
    }

    /// Helper: build a pure state |0><0| (all mass on first basis vector).
    fn pure_state(n: usize) -> DMatrix<f64> {
        let mut rho = DMatrix::zeros(n, n);
        rho[(0, 0)] = 1.0;
        rho
    }

    #[test]
    fn test_compute_crf_tensor_collapsed() {
        // Zero semantic gap, not cyclic: should collapse.
        let crf = compute_crf_tensor(0.0, false);
        assert_eq!(crf.control_mode, ControlMode::Collapsed);
        assert!(!crf.autopoietic_survival);
        assert!((crf.kinetic_potential).abs() < 1e-10);
    }

    #[test]
    fn test_compute_crf_tensor_kick() {
        // Large semantic gap + cyclic torsor: should kick.
        let crf = compute_crf_tensor(1.0, true);
        assert_eq!(crf.control_mode, ControlMode::Kick);
        assert!(crf.autopoietic_survival);
        assert!(crf.kinetic_potential > 0.0);
        assert!((crf.obstruction_phase - std::f64::consts::PI).abs() < 1e-10);
    }

    #[test]
    fn test_compute_crf_tensor_diffuse() {
        // Small but non-zero gap, not cyclic: should diffuse.
        let crf = compute_crf_tensor(0.01, false);
        assert_eq!(crf.control_mode, ControlMode::Diffuse);
        assert!(crf.autopoietic_survival);
    }

    #[test]
    fn test_crf_rotation_zero_phase() {
        let crf = CRFTensor {
            kinetic_potential: 5.0,
            obstruction_phase: 0.0,
            autopoietic_survival: true,
            control_mode: ControlMode::Diffuse,
        };
        // cos(0) = 1, so rotation = kinetic_potential * 1.0 = 5.0
        assert!((crf_rotation(&crf) - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_crf_rotation_pi_phase() {
        let crf = CRFTensor {
            kinetic_potential: 3.0,
            obstruction_phase: std::f64::consts::PI,
            autopoietic_survival: true,
            control_mode: ControlMode::Kick,
        };
        // cos(pi) = -1, so rotation = 3.0 * (-1.0) = -3.0
        assert!((crf_rotation(&crf) - (-3.0)).abs() < 1e-10);
    }

    #[test]
    fn test_lyapunov_value_pure_state_no_graph() {
        // Pure state: purity = 1.0, entropy = 0.
        let rho = pure_state(3);
        let weights = LyapunovWeights::default();
        let state = lyapunov_value(&rho, None, &weights);

        // Purity of |0><0| = Tr(rho^2) = 1.0
        assert!((state.purity - 1.0).abs() < 1e-10);
        // Entropy of a pure state = 0
        assert!(state.entropy.abs() < 1e-10);
    }

    #[test]
    fn test_lyapunov_value_maximally_mixed() {
        let n = 4;
        let rho = maximally_mixed(n);
        let weights = LyapunovWeights::default();
        let state = lyapunov_value(&rho, None, &weights);

        // Purity of maximally mixed = 1/n
        assert!((state.purity - 1.0 / n as f64).abs() < 1e-10);
        // Entropy of maximally mixed = ln(n)
        let expected_entropy = (n as f64).ln();
        assert!((state.entropy - expected_entropy).abs() < 1e-8);
    }

    #[test]
    fn test_lyapunov_controller_default_step() {
        let n = 3;
        let rho = maximally_mixed(n);
        let lap = GraphLaplacian::from_edges(n, &[(0, 1), (1, 2), (0, 2)]);
        let mut controller = LyapunovController::default();

        let (rho_new, crf, lyap) = controller.step(&rho, Some(&lap), None);

        // Evolved state should still have trace 1.
        let trace: f64 = (0..n).map(|i| rho_new[(i, i)]).sum();
        assert!((trace - 1.0).abs() < 1e-8, "trace should be preserved");

        // Lyapunov value should be non-negative.
        assert!(lyap.v >= -1e-10, "Lyapunov function must be non-negative");

        // CRF should have a valid control mode.
        assert!(matches!(
            crf.control_mode,
            ControlMode::Diffuse
                | ControlMode::Kick
                | ControlMode::Stabilize
                | ControlMode::Collapsed
        ));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l049__lyapunov_dynamics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lyapunov_dynamics.rs bytes=3789 sha256=1ee5330cfd896e60dfb427964e5ecd347b71fab8ed27a8257197139050cc6079

pub use crate::ascent::lambdas::l097::sbe::crf_tensor::{
    compute_crf_tensor, crf_rotation, lyapunov_value, CRFTensor, ControlMode, LyapunovController,
    LyapunovController as Controller, LyapunovState, LyapunovWeights,
};

pub use crate::ascent::lambdas::l097::sbe::spectral::{quantum_walk_step, spectral_evolve};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::spectral::GraphLaplacian;
    use nalgebra::DMatrix;

    fn maximally_mixed(n: usize) -> DMatrix<f64> {
        DMatrix::identity(n, n) / n as f64
    }

    fn pure_state(n: usize) -> DMatrix<f64> {
        let mut rho = DMatrix::zeros(n, n);
        rho[(0, 0)] = 1.0;
        rho
    }

    #[test]
    fn test_compute_crf_tensor_collapsed() {
        let crf = compute_crf_tensor(0.0, false);
        assert_eq!(crf.control_mode, ControlMode::Collapsed);
        assert!(!crf.autopoietic_survival);
        assert!((crf.kinetic_potential).abs() < 1e-10);
    }

    #[test]
    fn test_compute_crf_tensor_kick() {
        let crf = compute_crf_tensor(1.0, true);
        assert_eq!(crf.control_mode, ControlMode::Kick);
        assert!(crf.autopoietic_survival);
        assert!(crf.kinetic_potential > 0.0);
        assert!((crf.obstruction_phase - std::f64::consts::PI).abs() < 1e-10);
    }

    #[test]
    fn test_compute_crf_tensor_diffuse() {
        let crf = compute_crf_tensor(0.01, false);
        assert_eq!(crf.control_mode, ControlMode::Diffuse);
        assert!(crf.autopoietic_survival);
    }

    #[test]
    fn test_crf_rotation_zero_phase() {
        let crf = CRFTensor {
            kinetic_potential: 5.0,
            obstruction_phase: 0.0,
            autopoietic_survival: true,
            control_mode: ControlMode::Diffuse,
        };
        assert!((crf_rotation(&crf) - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_crf_rotation_pi_phase() {
        let crf = CRFTensor {
            kinetic_potential: 3.0,
            obstruction_phase: std::f64::consts::PI,
            autopoietic_survival: true,
            control_mode: ControlMode::Kick,
        };
        assert!((crf_rotation(&crf) - (-3.0)).abs() < 1e-10);
    }

    #[test]
    fn test_lyapunov_value_pure_state_no_graph() {
        let rho = pure_state(3);
        let weights = LyapunovWeights::default();
        let state = lyapunov_value(&rho, None, &weights);

        assert!((state.purity - 1.0).abs() < 1e-10);
        assert!(state.entropy.abs() < 1e-10);
    }

    #[test]
    fn test_lyapunov_value_maximally_mixed() {
        let n = 4;
        let rho = maximally_mixed(n);
        let weights = LyapunovWeights::default();
        let state = lyapunov_value(&rho, None, &weights);

        assert!((state.purity - 1.0 / n as f64).abs() < 1e-10);
        let expected_entropy = (n as f64).ln();
        assert!((state.entropy - expected_entropy).abs() < 1e-8);
    }

    #[test]
    fn test_lyapunov_controller_default_step() {
        let n = 3;
        let rho = maximally_mixed(n);
        let lap = GraphLaplacian::from_edges(n, &[(0, 1), (1, 2), (0, 2)]);
        let mut controller = LyapunovController::default();

        let (rho_new, crf, lyap) = controller.step(&rho, Some(&lap), None);

        let trace: f64 = (0..n).map(|i| rho_new[(i, i)]).sum();
        assert!((trace - 1.0).abs() < 1e-8, "trace should be preserved");

        assert!(lyap.v >= -1e-10, "Lyapunov function must be non-negative");

        assert!(matches!(
            crf.control_mode,
            ControlMode::Diffuse
                | ControlMode::Kick
                | ControlMode::Stabilize
                | ControlMode::Collapsed
        ));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lyapunov_dynamics.rs
