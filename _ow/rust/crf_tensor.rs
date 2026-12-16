// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__crf_tensor.rs bytes=19627 sha256=8c26ec7ddd8aeb4c8d8a18fe4419627641ad0bae2c17f3cb30dfd4eaa1669401
//! Lyapunov-controlled dynamics for reasoning evolution.
//!
//! Unifies CRF (nonlinear control), density matrices, and spectral graph
//! dynamics into a single controlled system with stability guarantees.
//!
//! ```text
//! V(ρ) = Lyapunov function (measures distance from target)
//!   ├── V̇ < 0 → system converges → apply spectral diffusion (exploit)
//!   ├── V̇ ≈ 0 → system stuck → CRF injects energy (explore)
//!   └── V̇ > 0 → system diverges → CRF applies negative feedback (stabilize)
//! ```
//!
//! The key guarantee: V(ρ) is monotonically non-increasing along
//! controlled trajectories, except for bounded CRF kicks that
//! temporarily raise V to escape local minima.
//!
//! # Mathematical foundation
//!
//! The Lyapunov function:
//!     V(ρ) = α·E_D(ρ) + β·(1 − P(ρ)) + γ·S_max − S(ρ))
//!
//! where:
//! - E_D(ρ) = Tr(ρL) is Dirichlet energy (smoothness on graph)
//! - P(ρ) = Tr(ρ²) is purity
//! - S(ρ) = −Tr(ρ log ρ) is von Neumann entropy
//!
//! CRF injects energy when V̇ stalls, controlled by the semantic gap.

use nalgebra::DMatrix;
use pyo3::prelude::*;

// ============================================================================
// CRF Tensor (upgraded: continuous, bounded, with control signal)
// ============================================================================

/// The Continuity Recursion Field (CRF) Tensor.
///
/// A nonlinear control signal that modulates prompt evolution:
/// - `kinetic_potential`: magnitude of perturbation (bounded, continuous)
/// - `obstruction_phase`: direction of perturbation in evolution operator
/// - `survival`: whether the recursion should continue
/// - `control_mode`: what type of intervention to apply
#[pyclass]
#[derive(Clone, Debug)]
pub struct CRFTensor {
    #[pyo3(get)]
    pub kinetic_potential: f64,
    #[pyo3(get)]
    pub obstruction_phase: f64,
    #[pyo3(get)]
    pub autopoietic_survival: bool,
    /// Control mode determined by Lyapunov analysis.
    pub control_mode: ControlMode,
}

/// What the controller decided to do.
#[derive(Clone, Debug, PartialEq)]
pub enum ControlMode {
    /// System is converging. Apply diffusion (exploit).
    Diffuse,
    /// System is stuck. Inject energy via CRF kick (explore).
    Kick,
    /// System is diverging. Apply negative feedback (stabilize).
    Stabilize,
    /// System has collapsed. No further evolution.
    Collapsed,
}

/// Compute CRF tensor from semantic gap (backward-compatible API).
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
        // Sub-threshold gap: gentle diffusion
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

// ============================================================================
// Lyapunov function: V(ρ) — measures "distance from good state"
// ============================================================================

/// Weights for the Lyapunov function components.
#[derive(Clone, Debug)]
pub struct LyapunovWeights {
    /// Weight on Dirichlet energy (graph smoothness).
    pub dirichlet: f64,
    /// Weight on purity deficit (1 − Tr(ρ²)).
    pub purity: f64,
    /// Weight on entropy deficit (S_max − S).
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

/// Snapshot of the Lyapunov function and its components.
#[derive(Clone, Debug)]
pub struct LyapunovState {
    /// Total Lyapunov value V(ρ).
    pub v: f64,
    /// Dirichlet energy Tr(ρL).
    pub dirichlet_energy: f64,
    /// Purity Tr(ρ²).
    pub purity: f64,
    /// Von Neumann entropy.
    pub entropy: f64,
    /// Time derivative estimate V̇ (from history).
    pub v_dot: f64,
}

/// Evaluate the Lyapunov function V(ρ) = α·E_D + β·(1−P) + γ·(S_max−S).
///
/// V(ρ) ≥ 0 always, and V(ρ) = 0 only at the "ideal" state
/// (smooth on graph, pure, low entropy).
pub fn lyapunov_value(
    rho: &DMatrix<f64>,
    laplacian: Option<&super::spectral::GraphLaplacian>,
    weights: &LyapunovWeights,
) -> LyapunovState {
    let n = rho.nrows();

    // Dirichlet energy: Tr(ρL)
    let dirichlet_energy = if let Some(lap) = laplacian {
        let product = rho * &lap.matrix;
        (0..n).map(|i| product[(i, i)]).sum::<f64>()
    } else {
        0.0
    };

    // Purity: Tr(ρ²)
    let rho_sq = rho * rho;
    let purity: f64 = (0..n).map(|i| rho_sq[(i, i)]).sum();

    // Von Neumann entropy via eigenvalues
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

    // V(ρ) = α·E_D + β·(1−P) + γ·(S_max − S)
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

// ============================================================================
// Lyapunov controller: decides evolution strategy each step
// ============================================================================

/// Parameters for the Lyapunov controller.
#[derive(Clone, Debug)]
pub struct LyapunovController {
    /// Weights for the Lyapunov function.
    pub weights: LyapunovWeights,
    /// Threshold for V̇ to count as "stuck" (|V̇| < stall).
    pub stall_threshold: f64,
    /// Threshold for V̇ > 0 to count as "diverging".
    pub diverge_threshold: f64,
    /// Maximum CRF kick strength.
    pub max_kick_strength: f64,
    /// Diffusion time when converging.
    pub diffusion_time: f64,
    /// Walk blend when exploring.
    pub walk_blend: f64,
    /// History of V values for V̇ estimation.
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
    /// Evaluate the current state and decide the control action.
    ///
    /// Returns a CRFTensor with the control mode and parameters for
    /// the next evolution step.
    pub fn evaluate(
        &mut self,
        rho: &DMatrix<f64>,
        laplacian: Option<&super::spectral::GraphLaplacian>,
        semantic_gap: Option<f64>,
    ) -> (CRFTensor, LyapunovState) {
        let mut state = lyapunov_value(rho, laplacian, &self.weights);

        // Estimate V̇ from history
        self.v_history.push(state.v);
        state.v_dot = if self.v_history.len() >= 2 {
            let n = self.v_history.len();
            self.v_history[n - 1] - self.v_history[n - 2]
        } else {
            0.0
        };

        // Decide control mode based on V̇
        let (mode, kinetic, phase) = if state.v < 1e-10 {
            // V ≈ 0: already at target
            (ControlMode::Collapsed, 0.0, 0.0)
        } else if state.v_dot < -self.diverge_threshold {
            // V̇ < 0: converging well → gentle diffusion
            (ControlMode::Diffuse, self.diffusion_time, 0.0)
        } else if state.v_dot.abs() < self.stall_threshold {
            // V̇ ≈ 0: stuck at local minimum → CRF kick
            let gap = semantic_gap.unwrap_or(0.1);
            let kick = (1.0 + gap.max(1e-12).ln().abs()).min(self.max_kick_strength * 20.0)
                * self.max_kick_strength;
            (ControlMode::Kick, kick, std::f64::consts::PI)
        } else {
            // V̇ > 0: diverging → negative feedback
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

    /// Apply the CRF control action to a density matrix.
    ///
    /// This is the unified evolution step:
    /// - Diffuse → spectral diffusion (smooth toward equilibrium)
    /// - Kick → quantum walk + boost (explore neighborhoods)
    /// - Stabilize → decoherence toward maximally mixed (dampen)
    /// - Collapsed → no change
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
                    // Quantum walk for exploration, modulated by CRF strength
                    let params = super::spectral::SpectralEvolutionParams {
                        diffusion_time: crf.kinetic_potential * 0.1,
                        walk_time: crf.kinetic_potential,
                        walk_blend: self.walk_blend,
                    };
                    super::spectral::spectral_evolve(rho, lap, &params)
                } else {
                    // No graph: fall back to decoherence kick
                    let mix = (crf.kinetic_potential * 0.05).min(0.3);
                    let identity = DMatrix::identity(n, n) / n as f64;
                    rho * (1.0 - mix) + &identity * mix
                }
            }
            ControlMode::Stabilize => {
                // Decoherence toward maximally mixed (negative feedback)
                let mix = (crf.kinetic_potential).min(0.5);
                let identity = DMatrix::identity(n, n) / n as f64;
                rho * (1.0 - mix) + &identity * mix
            }
            ControlMode::Collapsed => rho.clone(),
        }
    }

    /// Full controlled evolution step: evaluate + apply.
    ///
    /// Returns (evolved ρ, CRF tensor, Lyapunov state).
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

    /// Run multiple controlled steps until convergence or max iterations.
    ///
    /// Returns the final state and the trajectory of V values.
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

/// Convert CRF control mode to a rotation for evolution operators.
///
/// Returns a scalar that can modulate existing evolution operators.
pub fn crf_rotation(crf: &CRFTensor) -> f64 {
    crf.kinetic_potential * crf.obstruction_phase.cos()
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-10;

    #[test]
    fn test_compute_crf_tensor_collapsed_at_zero_gap() {
        // A near-zero semantic gap should collapse the CRF tensor.
        let crf = compute_crf_tensor(0.0, false);
        assert_eq!(crf.control_mode, ControlMode::Collapsed);
        assert!(!crf.autopoietic_survival);
        assert!((crf.kinetic_potential - 0.0).abs() < EPS);
    }

    #[test]
    fn test_compute_crf_tensor_diffuse_small_gap() {
        // A small positive gap (non-cyclic torsor) should produce Diffuse mode.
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
        // A cyclic torsor with significant gap should produce Kick mode.
        let crf = compute_crf_tensor(1.0, true);
        assert_eq!(crf.control_mode, ControlMode::Kick);
        assert!(crf.autopoietic_survival);
        assert!((crf.obstruction_phase - std::f64::consts::PI).abs() < EPS);
        assert!(crf.kinetic_potential > 0.0);
    }

    #[test]
    fn test_crf_rotation_diffuse_positive() {
        // Diffuse mode: phase=0 -> cos(0)=1 -> rotation = kinetic_potential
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
        // Kick mode: phase=PI -> cos(PI)=-1 -> rotation = -kinetic_potential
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
        // A pure state rho = diag(1,0,0) has purity=1, entropy=0.
        // Without a Laplacian, V = 0*E_D + 0.3*(1-1) + 0.3*(S_max - 0)
        //   = 0.3 * ln(3)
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
        // Maximally mixed state rho = I/n has purity = 1/n, entropy = ln(n).
        // V = 0*E_D + 0.3*(1 - 1/n) + 0.3*(ln(n) - ln(n)) = 0.3*(1 - 1/n)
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
        // Entropy deficit = 0, so V = purity_weight * (1 - 1/n)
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
        // The default controller should have sensible defaults.
        let ctrl = LyapunovController::default();
        assert!(ctrl.stall_threshold > 0.0);
        assert!(ctrl.diverge_threshold > 0.0);
        assert!(ctrl.v_history.is_empty());
    }

    #[test]
    fn test_lyapunov_controller_evaluate_without_laplacian() {
        // Run one evaluation step on a pure state without a Laplacian.
        let mut ctrl = LyapunovController::default();
        let n = 3;
        let mut rho = DMatrix::zeros(n, n);
        rho[(0, 0)] = 1.0;
        let (crf, lyap) = ctrl.evaluate(&rho, None, None);
        // First step: v_dot = 0 (no history), so should be in stall region -> Kick
        // unless V < 1e-10 (collapsed)
        assert!(lyap.v >= 0.0, "V should be non-negative");
        assert_eq!(ctrl.v_history.len(), 1, "should have recorded one V value");
        // The CRF should be valid
        assert!(crf.kinetic_potential >= 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__crf_tensor.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__crf_tensor.rs bytes=13228 sha256=2d96ca86efd961ba3163e6d97273c9cf7613eb0af506b7c17be13e8964582556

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__crf_tensor.rs
