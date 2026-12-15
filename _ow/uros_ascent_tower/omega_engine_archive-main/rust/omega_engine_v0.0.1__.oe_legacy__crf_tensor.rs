
use nalgebra::DMatrix;
use pyo3::prelude::*;

#[pyclass]
#[derive(Clone, Debug)]
pub struct CRFTensor {
    #[pyo3(get)]
    pub kinetic_potential: f64,
    #[pyo3(get)]
    pub obstruction_phase: f64,
    #[pyo3(get)]
    pub autopoietic_survival: bool,
    pub control_mode: ControlMode,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ControlMode {
    Diffuse,
    Kick,
    Stabilize,
    Collapsed,
}

#[pyfunction]
pub fn compute_crf_tensor(semantic_gap: f64, is_cyclic_torsor: bool) -> CRFTensor {
    if is_cyclic_torsor && semantic_gap > 1e-5 {
        let kinetic = (1.0 + semantic_gap.max(1e-12).ln().abs()).min(20.0);
        CRFTensor {
            kinetic_potential: kinetic,
            obstruction_phase: std::f64::consts::PI,
            autopoietic_survival: true,
            control_mode: ControlMode::Kick,
        }
    } else if semantic_gap > 1e-10 {
        let kinetic = semantic_gap.max(1e-12).ln().abs().min(5.0) * 0.1;
        CRFTensor {
            kinetic_potential: kinetic,
            obstruction_phase: 0.0,
            autopoietic_survival: true,
            control_mode: ControlMode::Diffuse,
        }
    } else {
        CRFTensor {
            kinetic_potential: 0.0,
            obstruction_phase: 0.0,
            autopoietic_survival: false,
            control_mode: ControlMode::Collapsed,
        }
    }
}

#[derive(Clone, Debug)]
pub struct LyapunovWeights {
    pub dirichlet: f64,
    pub purity: f64,
    pub entropy: f64,
}

impl Default for LyapunovWeights {
    fn default() -> Self {
        LyapunovWeights {
            dirichlet: 0.4,
            purity: 0.3,
            entropy: 0.3,
        }
    }
}

#[derive(Clone, Debug)]
pub struct LyapunovState {
    pub v: f64,
    pub dirichlet_energy: f64,
    pub purity: f64,
    pub entropy: f64,
    pub v_dot: f64,
}

pub fn lyapunov_value(
    rho: &DMatrix<f64>,
    laplacian: Option<&super::spectral::GraphLaplacian>,
    weights: &LyapunovWeights,
) -> LyapunovState {
    let n = rho.nrows();

    let dirichlet_energy = if let Some(lap) = laplacian {
        let product = rho * &lap.matrix;
        (0..n).map(|i| product[(i, i)]).sum::<f64>()
    } else {
        0.0
    };

    let rho_sq = rho * rho;
    let purity: f64 = (0..n).map(|i| rho_sq[(i, i)]).sum();

    let eig = nalgebra::SymmetricEigen::new(rho.clone());
    let mut entropy = 0.0;
    {
        let mut __iter = (eig.eigenvalues.iter()).into_iter();
        loop {
            match __iter.next() {
                Some(&lambda) => {
                    if lambda > 1e-15 {
                        entropy -= lambda * lambda.ln();
                    }
                }
                None => break,
            }
        }
    }

    let s_max = (n as f64).ln();

    let v = weights.dirichlet * dirichlet_energy
        + weights.purity * (1.0 - purity).max(0.0)
        + weights.entropy * (s_max - entropy).max(0.0);

    LyapunovState {
        v,
        dirichlet_energy,
        purity,
        entropy,
        v_dot: 0.0, // caller fills from history
    }
}

#[derive(Clone, Debug)]
pub struct LyapunovController {
    pub weights: LyapunovWeights,
    pub stall_threshold: f64,
    pub diverge_threshold: f64,
    pub max_kick_strength: f64,
    pub diffusion_time: f64,
    pub walk_blend: f64,
    pub v_history: Vec<f64>,
}

impl Default for LyapunovController {
    fn default() -> Self {
        LyapunovController {
            weights: LyapunovWeights::default(),
            stall_threshold: 0.01,
            diverge_threshold: 0.05,
            max_kick_strength: 0.3,
            diffusion_time: 0.1,
            walk_blend: 0.5,
            v_history: Vec::new(),
        }
    }
}

impl LyapunovController {
    pub fn evaluate(
        &mut self,
        rho: &DMatrix<f64>,
        laplacian: Option<&super::spectral::GraphLaplacian>,
        semantic_gap: Option<f64>,
    ) -> (CRFTensor, LyapunovState) {
        let mut state = lyapunov_value(rho, laplacian, &self.weights);

        self.v_history.push(state.v);
        state.v_dot = if self.v_history.len() >= 2 {
            let n = self.v_history.len();
            self.v_history[n - 1] - self.v_history[n - 2]
        } else {
            0.0
        };

        let (mode, kinetic, phase) = if state.v < 1e-10 {
            (ControlMode::Collapsed, 0.0, 0.0)
        } else if state.v_dot < -self.diverge_threshold {
            (ControlMode::Diffuse, self.diffusion_time, 0.0)
        } else if state.v_dot.abs() < self.stall_threshold {
            let gap = semantic_gap.unwrap_or(0.1);
            let kick = (1.0 + gap.max(1e-12).ln().abs()).min(self.max_kick_strength * 20.0)
                * self.max_kick_strength;
            (ControlMode::Kick, kick, std::f64::consts::PI)
        } else {
            let stabilize_strength = state.v_dot.min(1.0) * 0.5;
            (
                ControlMode::Stabilize,
                stabilize_strength,
                std::f64::consts::PI,
            )
        };

        let survival = mode != ControlMode::Collapsed;

        let crf = CRFTensor {
            kinetic_potential: kinetic,
            obstruction_phase: phase,
            autopoietic_survival: survival,
            control_mode: mode,
        };

        (crf, state)
    }

    pub fn apply(
        &self,
        rho: &DMatrix<f64>,
        crf: &CRFTensor,
        laplacian: Option<&super::spectral::GraphLaplacian>,
    ) -> DMatrix<f64> {
        let n = rho.nrows();

        match crf.control_mode {
            ControlMode::Diffuse => {
                if let Some(lap) = laplacian {
                    super::spectral::spectral_diffusion(rho, lap, crf.kinetic_potential)
                } else {
                    rho.clone()
                }
            }
            ControlMode::Kick => {
                if let Some(lap) = laplacian {
                    let params = super::spectral::SpectralEvolutionParams {
                        diffusion_time: crf.kinetic_potential * 0.1,
                        walk_time: crf.kinetic_potential,
                        walk_blend: self.walk_blend,
                    };
                    super::spectral::spectral_evolve(rho, lap, &params)
                } else {
                    let mix = (crf.kinetic_potential * 0.05).min(0.3);
                    let identity = DMatrix::identity(n, n) / n as f64;
                    rho * (1.0 - mix) + &identity * mix
                }
            }
            ControlMode::Stabilize => {
                let mix = (crf.kinetic_potential).min(0.5);
                let identity = DMatrix::identity(n, n) / n as f64;
                rho * (1.0 - mix) + &identity * mix
            }
            ControlMode::Collapsed => rho.clone(),
        }
    }

    pub fn step(
        &mut self,
        rho: &DMatrix<f64>,
        laplacian: Option<&super::spectral::GraphLaplacian>,
        semantic_gap: Option<f64>,
    ) -> (DMatrix<f64>, CRFTensor, LyapunovState) {
        let (crf, lyap) = self.evaluate(rho, laplacian, semantic_gap);
        let rho_new = self.apply(rho, &crf, laplacian);
        (rho_new, crf, lyap)
    }

    pub fn converge(
        &mut self,
        rho: &DMatrix<f64>,
        laplacian: Option<&super::spectral::GraphLaplacian>,
        max_steps: usize,
        v_target: f64,
    ) -> (DMatrix<f64>, Vec<LyapunovState>) {
        let mut current = rho.clone();
        let mut trajectory = Vec::with_capacity(max_steps);

        {
            let mut __iter = (0..max_steps).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        let (rho_new, _crf, lyap) = self.step(&current, laplacian, None);
                        let converged = lyap.v < v_target;
                        trajectory.push(lyap);
                        current = rho_new;

                        if converged {
                            break;
                        }
                    }
                    None => break,
                }
            }
        }

        (current, trajectory)
    }
}

pub fn crf_rotation(crf: &CRFTensor) -> f64 {
    crf.kinetic_potential * crf.obstruction_phase.cos()
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-10;

    #[test]
    fn test_compute_crf_tensor_collapsed_at_zero_gap() {
        let crf = compute_crf_tensor(0.0, false);
        assert_eq!(crf.control_mode, ControlMode::Collapsed);
        assert!(!crf.autopoietic_survival);
        assert!((crf.kinetic_potential - 0.0).abs() < EPS);
    }

    #[test]
    fn test_compute_crf_tensor_diffuse_small_gap() {
        let crf = compute_crf_tensor(0.001, false);
        assert_eq!(crf.control_mode, ControlMode::Diffuse);
        assert!(crf.autopoietic_survival);
        assert!(
            crf.kinetic_potential > 0.0,
            "kinetic should be positive for diffusion"
        );
        assert!((crf.obstruction_phase - 0.0).abs() < EPS);
    }

    #[test]
    fn test_compute_crf_tensor_kick_cyclic_torsor() {
        let crf = compute_crf_tensor(1.0, true);
        assert_eq!(crf.control_mode, ControlMode::Kick);
        assert!(crf.autopoietic_survival);
        assert!((crf.obstruction_phase - std::f64::consts::PI).abs() < EPS);
        assert!(crf.kinetic_potential > 0.0);
    }

    #[test]
    fn test_crf_rotation_diffuse_positive() {
        let crf = CRFTensor {
            kinetic_potential: 2.5,
            obstruction_phase: 0.0,
            autopoietic_survival: true,
            control_mode: ControlMode::Diffuse,
        };
        let rot = crf_rotation(&crf);
        assert!((rot - 2.5).abs() < EPS, "expected 2.5, got {}", rot);
    }

    #[test]
    fn test_crf_rotation_kick_negative() {
        let crf = CRFTensor {
            kinetic_potential: 3.0,
            obstruction_phase: std::f64::consts::PI,
            autopoietic_survival: true,
            control_mode: ControlMode::Kick,
        };
        let rot = crf_rotation(&crf);
        assert!((rot - (-3.0)).abs() < EPS, "expected -3.0, got {}", rot);
    }

    #[test]
    fn test_lyapunov_value_pure_state_no_laplacian() {
        let n = 3;
        let mut rho = DMatrix::zeros(n, n);
        rho[(0, 0)] = 1.0;
        let weights = LyapunovWeights::default();
        let state = lyapunov_value(&rho, None, &weights);
        assert!(
            (state.purity - 1.0).abs() < EPS,
            "pure state purity should be 1.0, got {}",
            state.purity
        );
        assert!(
            state.entropy.abs() < EPS,
            "pure state entropy should be 0, got {}",
            state.entropy
        );
        assert!(
            state.dirichlet_energy.abs() < EPS,
            "no Laplacian means E_D = 0"
        );
        let s_max = (n as f64).ln();
        let expected_v = weights.entropy * s_max;
        assert!(
            (state.v - expected_v).abs() < EPS,
            "V should be {} for pure state without Laplacian, got {}",
            expected_v,
            state.v
        );
    }

    #[test]
    fn test_lyapunov_value_maximally_mixed() {
        let n = 4;
        let rho = DMatrix::identity(n, n) / n as f64;
        let weights = LyapunovWeights::default();
        let state = lyapunov_value(&rho, None, &weights);
        let expected_purity = 1.0 / n as f64;
        assert!(
            (state.purity - expected_purity).abs() < 1e-8,
            "maximally mixed purity should be {}, got {}",
            expected_purity,
            state.purity
        );
        let expected_entropy = (n as f64).ln();
        assert!(
            (state.entropy - expected_entropy).abs() < 1e-8,
            "maximally mixed entropy should be {}, got {}",
            expected_entropy,
            state.entropy
        );
        let expected_v = weights.purity * (1.0 - expected_purity);
        assert!(
            (state.v - expected_v).abs() < 1e-8,
            "V should be {} for maximally mixed without Laplacian, got {}",
            expected_v,
            state.v
        );
    }

    #[test]
    fn test_lyapunov_controller_default_creation() {
        let ctrl = LyapunovController::default();
        assert!(ctrl.stall_threshold > 0.0);
        assert!(ctrl.diverge_threshold > 0.0);
        assert!(ctrl.v_history.is_empty());
    }

    #[test]
    fn test_lyapunov_controller_evaluate_without_laplacian() {
        let mut ctrl = LyapunovController::default();
        let n = 3;
        let mut rho = DMatrix::zeros(n, n);
        rho[(0, 0)] = 1.0;
        let (crf, lyap) = ctrl.evaluate(&rho, None, None);
        assert!(lyap.v >= 0.0, "V should be non-negative");
        assert_eq!(ctrl.v_history.len(), 1, "should have recorded one V value");
        assert!(crf.kinetic_potential >= 0.0);
    }
}
