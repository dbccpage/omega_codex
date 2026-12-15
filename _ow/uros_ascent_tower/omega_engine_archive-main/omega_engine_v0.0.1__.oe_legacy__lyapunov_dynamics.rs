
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
