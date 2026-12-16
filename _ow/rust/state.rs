// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__state.rs bytes=16130 sha256=e421bef53eff71a45dadd7500d569e4014d3a1dca8f3b139b5ef6b84b39ad10a
//! QuipState — the core density matrix over fragment space.
//!
//! Wraps `CognitiveState` and adds QUIP-specific tracking:
//! entropy history, phase, measurement count, spectral evolution.

use nalgebra::DMatrix;
use rand::RngExt;
use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l097::quantum_density::{CognitiveState, DensityMatrix};

use super::ablation::{classify_importance, AblationResult};
use super::basis::{FragmentBasis, PromptRealization};
use super::entropy::{EntropyTracker, QuipPhase};
use super::evolution;

// ============================================================================
// QuipState
// ============================================================================

/// The quantum state of a prompt: a density matrix over fragment basis vectors.
///
/// Wraps `CognitiveState` (which holds the serializable density matrix)
/// and adds QUIP-specific tracking: entropy history, phase, measurement count.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuipState {
    /// The fragment basis this state lives over.
    pub basis: FragmentBasis,
    /// The underlying quantum cognitive state (density matrix + cached metrics).
    pub cognitive_state: CognitiveState,
    /// Entropy values after each operation (for phase detection).
    pub entropy_history: Vec<f64>,
    /// Purity values after each operation.
    pub purity_history: Vec<f64>,
    /// Number of measurements performed.
    pub measurement_count: u64,
    /// Current phase classification.
    pub phase: QuipPhase,
}

impl QuipState {
    /// Create a maximally mixed state: no preference over fragments.
    ///
    /// ρ = I/d where d = number of fragments.
    pub fn maximally_mixed(basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(dim > 0, "FragmentBasis must have at least one fragment");
        let cs = CognitiveState::maximally_mixed(dim, None);
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    /// Create a pure state concentrated on a single fragment.
    ///
    /// ρ = |idx⟩⟨idx| — all weight on fragment `idx`.
    pub fn pure(fragment_idx: usize, basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(fragment_idx < dim, "fragment_idx out of bounds");
        let mut state_vec = vec![0.0; dim];
        state_vec[fragment_idx] = 1.0;
        let cs = CognitiveState::pure(&state_vec, format!("pure|{}⟩", fragment_idx), None)
            .expect("pure state construction should not fail for valid input");
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    /// Create a state with correlation priors baked into the density matrix.
    ///
    /// Starts from maximally mixed and applies off-diagonal correlations
    /// from the basis priors, then projects to nearest valid density matrix.
    pub fn with_correlation_prior(basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(dim > 0, "FragmentBasis must have at least one fragment");

        let mut rho = DMatrix::identity(dim, dim) / dim as f64;

        {
            let mut __iter = (&basis.correlation_priors).into_iter();
            loop {
                match __iter.next() {
                    Some((&(i, j), &corr)) => {
                        if i < dim && j < dim && i != j {
                            let off_diag = corr / dim as f64;
                            rho[(i, j)] = off_diag;
                            rho[(j, i)] = off_diag;
                        }
                    }
                    None => break,
                }
            }
        }

        // Project to nearest valid density matrix
        let eig = nalgebra::SymmetricEigen::new(rho);
        let n = eig.eigenvalues.len();
        let mut clamped = DMatrix::zeros(dim, dim);
        let mut trace = 0.0;
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(k) => {
                        let lambda = eig.eigenvalues[k].max(0.0);
                        trace += lambda;
                        let v = eig.eigenvectors.column(k);
                        clamped += lambda * v * v.transpose();
                    }
                    None => break,
                }
            }
        }
        if trace > 1e-15 {
            clamped /= trace;
        }

        let dm = DensityMatrix { rho: clamped };
        let cs = CognitiveState::from_density_matrix(&dm, "correlated_prior".into(), None);
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    /// Dimension of the fragment Hilbert space.
    pub fn dim(&self) -> usize {
        self.basis.dim()
    }

    /// Current entropy.
    pub fn entropy(&self) -> f64 {
        self.cognitive_state.entropy
    }

    /// Current purity.
    pub fn purity(&self) -> f64 {
        self.cognitive_state.purity
    }

    /// Stochastic fragment activation: Born rule sampling from diagonal.
    pub fn stochastic_fragment_activation(&mut self) -> PromptRealization {
        let dm = self.cognitive_state.density_matrix();
        let dim = dm.dimension();
        let diagonal: Vec<f64> = (0..dim).map(|i| dm.rho[(i, i)].max(0.0)).collect();

        let mut rng = rand::rng();
        let mut included = Vec::new();

        let total: f64 = diagonal.iter().sum();
        {
            let mut __iter = (diagonal.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &p_i)) => {
                        let prob = if total > 1e-15 {
                            p_i / total
                        } else {
                            1.0 / dim as f64
                        };
                        if rng.random::<f64>() < prob * dim as f64 * 0.5 {
                            included.push(i);
                        }
                    }
                    None => break,
                }
            }
        }

        if included.is_empty() {
            let best = diagonal
                .iter()
                .enumerate()
                .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
                .map(|(i, _)| i)
                .unwrap_or(0);
            included.push(best);
        }

        self.measurement_count += 1;

        PromptRealization {
            included_fragments: included,
            entropy_at_measurement: self.entropy(),
            measurement_id: self.measurement_count,
        }
    }

    /// Apply a unitary transformation to the density matrix.
    pub fn apply_unitary(&mut self, u: &DMatrix<f64>) {
        self.cognitive_state.perturb_unitary(u);
        self.record_history();
    }

    /// Apply verdict-driven Kraus evolution (boost selected fragments).
    pub fn apply_verdict_evolution(&mut self, indices: &[usize], boost_strength: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::kraus_verdict_evolution(&dm.rho, indices, boost_strength);
        self.set_rho(evolved, "verdict_evolution");
    }

    /// Apply verdict-driven penalization (suppress selected fragments).
    pub fn apply_verdict_penalization(&mut self, indices: &[usize], penalty_strength: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::kraus_verdict_penalization(&dm.rho, indices, penalty_strength);
        self.set_rho(evolved, "verdict_penalization");
    }

    /// Apply decoherence: mix toward maximally mixed state.
    pub fn apply_decoherence(&mut self, mix_rate: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::decoherence(&dm.rho, mix_rate);
        self.set_rho(evolved, "decoherence_applied");
    }

    /// Distill the state via spectral sharpening: ρ' = ρ^p / Tr(ρ^p).
    pub fn distill(&mut self, power: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::spectral_sharpen(&dm.rho, power);
        self.set_rho(evolved, "distillation_applied");
    }

    /// Apply spectral diffusion step using the fragment correlation graph.
    ///
    /// Builds a GraphLaplacian from the basis correlation priors,
    /// then applies heat kernel evolution.
    pub fn spectral_diffusion_step(&mut self, diffusion_time: f64) {
        use crate::ascent::lambdas::l097::sbe::spectral::{spectral_diffusion, GraphLaplacian};
        let laplacian =
            GraphLaplacian::from_correlations(self.dim(), &self.basis.correlation_priors);
        let dm = self.cognitive_state.density_matrix();
        let evolved = spectral_diffusion(&dm.rho, &laplacian, diffusion_time);
        self.set_rho(evolved, "spectral_diffusion");
    }

    /// Apply quantum walk step using the fragment correlation graph.
    pub fn quantum_walk_step(&mut self, walk_time: f64) {
        use crate::ascent::lambdas::l097::sbe::spectral::{quantum_walk_step, GraphLaplacian};
        let laplacian =
            GraphLaplacian::from_correlations(self.dim(), &self.basis.correlation_priors);
        let dm = self.cognitive_state.density_matrix();
        let evolved = quantum_walk_step(&dm.rho, &laplacian, walk_time);
        self.set_rho(evolved, "quantum_walk");
    }

    /// Combined spectral evolution (blend of diffusion + walk).
    pub fn spectral_evolve_step(
        &mut self,
        params: &crate::ascent::lambdas::l097::sbe::spectral::SpectralEvolutionParams,
    ) {
        use crate::ascent::lambdas::l097::sbe::spectral::{spectral_evolve, GraphLaplacian};
        let laplacian =
            GraphLaplacian::from_correlations(self.dim(), &self.basis.correlation_priors);
        let dm = self.cognitive_state.density_matrix();
        let evolved = spectral_evolve(&dm.rho, &laplacian, params);
        self.set_rho(evolved, "spectral_evolve");
    }

    /// Update the phase classification based on entropy history.
    pub fn update_phase(&mut self) {
        let tracker = EntropyTracker::default();
        self.phase = tracker.detect_phase(&self.entropy_history);
    }

    /// Ablation study: measure each fragment's importance.
    pub fn ablation_study(&self) -> Vec<AblationResult> {
        let dm = self.cognitive_state.density_matrix();
        let dim = dm.dimension();
        let full_entropy = self.entropy();
        let mut results = Vec::with_capacity(dim);

        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(remove_idx) => {
                        let reduced_dim = dim - 1;
                        if reduced_dim == 0 {
                            results.push(AblationResult {
                                removed_fragment: remove_idx,
                                entropy_before: full_entropy,
                                entropy_after: 0.0,
                                entropy_delta: -full_entropy,
                                importance: super::ablation::FragmentImportance::Structural,
                            });
                            continue;
                        }

                        let mut reduced = DMatrix::zeros(reduced_dim, reduced_dim);
                        let mut ri = 0;
                        {
                            let mut __iter = (0..dim).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(i) => {
                                        if i == remove_idx {
                                            continue;
                                        }
                                        let mut rj = 0;
                                        {
                                            let mut __iter = (0..dim).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(j) => {
                                                        if j == remove_idx {
                                                            continue;
                                                        }
                                                        reduced[(ri, rj)] = dm.rho[(i, j)];
                                                        rj += 1;
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        ri += 1;
                                    }
                                    None => break,
                                }
                            }
                        }

                        let trace: f64 = (0..reduced_dim).map(|k| reduced[(k, k)]).sum();
                        if trace > 1e-15 {
                            reduced /= trace;
                        }

                        let reduced_dm = DensityMatrix { rho: reduced };
                        let reduced_entropy = reduced_dm.von_neumann_entropy();
                        let delta = reduced_entropy - full_entropy;
                        let importance = classify_importance(delta, full_entropy);

                        results.push(AblationResult {
                            removed_fragment: remove_idx,
                            entropy_before: full_entropy,
                            entropy_after: reduced_entropy,
                            entropy_delta: delta,
                            importance,
                        });
                    }
                    None => break,
                }
            }
        }

        results
    }

    /// SVD topological preconditioning.
    pub fn svd_topological_preconditioning(&self, epsilon: f64) -> (Vec<f64>, usize) {
        let dm = self.cognitive_state.density_matrix();
        let svd = nalgebra::SVD::new(dm.rho.clone(), false, false);
        let singular_values = svd.singular_values;

        let dominant_eigenvalues: Vec<f64> = singular_values
            .iter()
            .filter(|&&val| val > epsilon)
            .copied()
            .collect();
        let rank = dominant_eigenvalues.len();

        (dominant_eigenvalues, rank)
    }

    // -- Internal helpers --

    /// Set a new density matrix, update cognitive state and record history.
    fn set_rho(&mut self, rho: DMatrix<f64>, label: &str) {
        let dm = DensityMatrix { rho };
        self.cognitive_state = CognitiveState::from_density_matrix(&dm, label.into(), None);
        self.record_history();
    }

    /// Record entropy and purity in history.
    fn record_history(&mut self) {
        self.entropy_history.push(self.cognitive_state.entropy);
        self.purity_history.push(self.cognitive_state.purity);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__state.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__state.rs bytes=13436 sha256=648b5d0b0063edb59fbdb25022e060e1bc55ba849b40c2d47d12d6fba4b33224

use nalgebra::DMatrix;
use rand::RngExt;
use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l097::quantum_density::{CognitiveState, DensityMatrix};

use super::ablation::{classify_importance, AblationResult};
use super::basis::{FragmentBasis, PromptRealization};
use super::entropy::{EntropyTracker, QuipPhase};
use super::evolution;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuipState {
    pub basis: FragmentBasis,
    pub cognitive_state: CognitiveState,
    pub entropy_history: Vec<f64>,
    pub purity_history: Vec<f64>,
    pub measurement_count: u64,
    pub phase: QuipPhase,
}

impl QuipState {
    pub fn maximally_mixed(basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(dim > 0, "FragmentBasis must have at least one fragment");
        let cs = CognitiveState::maximally_mixed(dim, None);
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    pub fn pure(fragment_idx: usize, basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(fragment_idx < dim, "fragment_idx out of bounds");
        let mut state_vec = vec![0.0; dim];
        state_vec[fragment_idx] = 1.0;
        let cs = CognitiveState::pure(&state_vec, format!("pure|{}⟩", fragment_idx), None)
            .expect("pure state construction should not fail for valid input");
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    pub fn with_correlation_prior(basis: FragmentBasis) -> Self {
        let dim = basis.dim();
        assert!(dim > 0, "FragmentBasis must have at least one fragment");

        let mut rho = DMatrix::identity(dim, dim) / dim as f64;

        {
            let mut __iter = (&basis.correlation_priors).into_iter();
            loop {
                match __iter.next() {
                    Some((&(i, j), &corr)) => {
                        if i < dim && j < dim && i != j {
                            let off_diag = corr / dim as f64;
                            rho[(i, j)] = off_diag;
                            rho[(j, i)] = off_diag;
                        }
                    }
                    None => break,
                }
            }
        }

        let eig = nalgebra::SymmetricEigen::new(rho);
        let n = eig.eigenvalues.len();
        let mut clamped = DMatrix::zeros(dim, dim);
        let mut trace = 0.0;
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(k) => {
                        let lambda = eig.eigenvalues[k].max(0.0);
                        trace += lambda;
                        let v = eig.eigenvectors.column(k);
                        clamped += lambda * v * v.transpose();
                    }
                    None => break,
                }
            }
        }
        if trace > 1e-15 {
            clamped /= trace;
        }

        let dm = DensityMatrix { rho: clamped };
        let cs = CognitiveState::from_density_matrix(&dm, "correlated_prior".into(), None);
        let entropy = cs.entropy;
        let purity = cs.purity;
        Self {
            basis,
            cognitive_state: cs,
            entropy_history: vec![entropy],
            purity_history: vec![purity],
            measurement_count: 0,
            phase: QuipPhase::Unobserved,
        }
    }

    pub fn dim(&self) -> usize {
        self.basis.dim()
    }

    pub fn entropy(&self) -> f64 {
        self.cognitive_state.entropy
    }

    pub fn purity(&self) -> f64 {
        self.cognitive_state.purity
    }

    pub fn stochastic_fragment_activation(&mut self) -> PromptRealization {
        let dm = self.cognitive_state.density_matrix();
        let dim = dm.dimension();
        let diagonal: Vec<f64> = (0..dim).map(|i| dm.rho[(i, i)].max(0.0)).collect();

        let mut rng = rand::rng();
        let mut included = Vec::new();

        let total: f64 = diagonal.iter().sum();
        {
            let mut __iter = (diagonal.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &p_i)) => {
                        let prob = if total > 1e-15 {
                            p_i / total
                        } else {
                            1.0 / dim as f64
                        };
                        if rng.random::<f64>() < prob * dim as f64 * 0.5 {
                            included.push(i);
                        }
                    }
                    None => break,
                }
            }
        }

        if included.is_empty() {
            let best = diagonal
                .iter()
                .enumerate()
                .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
                .map(|(i, _)| i)
                .unwrap_or(0);
            included.push(best);
        }

        self.measurement_count += 1;

        PromptRealization {
            included_fragments: included,
            entropy_at_measurement: self.entropy(),
            measurement_id: self.measurement_count,
        }
    }

    pub fn apply_unitary(&mut self, u: &DMatrix<f64>) {
        self.cognitive_state.perturb_unitary(u);
        self.record_history();
    }

    pub fn apply_verdict_evolution(&mut self, indices: &[usize], boost_strength: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::kraus_verdict_evolution(&dm.rho, indices, boost_strength);
        self.set_rho(evolved, "verdict_evolution");
    }

    pub fn apply_verdict_penalization(&mut self, indices: &[usize], penalty_strength: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::kraus_verdict_penalization(&dm.rho, indices, penalty_strength);
        self.set_rho(evolved, "verdict_penalization");
    }

    pub fn apply_decoherence(&mut self, mix_rate: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::decoherence(&dm.rho, mix_rate);
        self.set_rho(evolved, "decoherence_applied");
    }

    pub fn distill(&mut self, power: f64) {
        let dm = self.cognitive_state.density_matrix();
        let evolved = evolution::spectral_sharpen(&dm.rho, power);
        self.set_rho(evolved, "distillation_applied");
    }

    pub fn spectral_diffusion_step(&mut self, diffusion_time: f64) {
        use crate::ascent::lambdas::l097::sbe::spectral::{spectral_diffusion, GraphLaplacian};
        let laplacian =
            GraphLaplacian::from_correlations(self.dim(), &self.basis.correlation_priors);
        let dm = self.cognitive_state.density_matrix();
        let evolved = spectral_diffusion(&dm.rho, &laplacian, diffusion_time);
        self.set_rho(evolved, "spectral_diffusion");
    }

    pub fn quantum_walk_step(&mut self, walk_time: f64) {
        use crate::ascent::lambdas::l097::sbe::spectral::{quantum_walk_step, GraphLaplacian};
        let laplacian =
            GraphLaplacian::from_correlations(self.dim(), &self.basis.correlation_priors);
        let dm = self.cognitive_state.density_matrix();
        let evolved = quantum_walk_step(&dm.rho, &laplacian, walk_time);
        self.set_rho(evolved, "quantum_walk");
    }

    pub fn spectral_evolve_step(
        &mut self,
        params: &crate::ascent::lambdas::l097::sbe::spectral::SpectralEvolutionParams,
    ) {
        use crate::ascent::lambdas::l097::sbe::spectral::{spectral_evolve, GraphLaplacian};
        let laplacian =
            GraphLaplacian::from_correlations(self.dim(), &self.basis.correlation_priors);
        let dm = self.cognitive_state.density_matrix();
        let evolved = spectral_evolve(&dm.rho, &laplacian, params);
        self.set_rho(evolved, "spectral_evolve");
    }

    pub fn update_phase(&mut self) {
        let tracker = EntropyTracker::default();
        self.phase = tracker.detect_phase(&self.entropy_history);
    }

    pub fn ablation_study(&self) -> Vec<AblationResult> {
        let dm = self.cognitive_state.density_matrix();
        let dim = dm.dimension();
        let full_entropy = self.entropy();
        let mut results = Vec::with_capacity(dim);

        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(remove_idx) => {
                        let reduced_dim = dim - 1;
                        if reduced_dim == 0 {
                            results.push(AblationResult {
                                removed_fragment: remove_idx,
                                entropy_before: full_entropy,
                                entropy_after: 0.0,
                                entropy_delta: -full_entropy,
                                importance: super::ablation::FragmentImportance::Structural,
                            });
                            continue;
                        }

                        let mut reduced = DMatrix::zeros(reduced_dim, reduced_dim);
                        let mut ri = 0;
                        {
                            let mut __iter = (0..dim).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(i) => {
                                        if i == remove_idx {
                                            continue;
                                        }
                                        let mut rj = 0;
                                        {
                                            let mut __iter = (0..dim).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(j) => {
                                                        if j == remove_idx {
                                                            continue;
                                                        }
                                                        reduced[(ri, rj)] = dm.rho[(i, j)];
                                                        rj += 1;
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        ri += 1;
                                    }
                                    None => break,
                                }
                            }
                        }

                        let trace: f64 = (0..reduced_dim).map(|k| reduced[(k, k)]).sum();
                        if trace > 1e-15 {
                            reduced /= trace;
                        }

                        let reduced_dm = DensityMatrix { rho: reduced };
                        let reduced_entropy = reduced_dm.von_neumann_entropy();
                        let delta = reduced_entropy - full_entropy;
                        let importance = classify_importance(delta, full_entropy);

                        results.push(AblationResult {
                            removed_fragment: remove_idx,
                            entropy_before: full_entropy,
                            entropy_after: reduced_entropy,
                            entropy_delta: delta,
                            importance,
                        });
                    }
                    None => break,
                }
            }
        }

        results
    }

    pub fn svd_topological_preconditioning(&self, epsilon: f64) -> (Vec<f64>, usize) {
        let dm = self.cognitive_state.density_matrix();
        let svd = nalgebra::SVD::new(dm.rho.clone(), false, false);
        let singular_values = svd.singular_values;

        let dominant_eigenvalues: Vec<f64> = singular_values
            .iter()
            .filter(|&&val| val > epsilon)
            .copied()
            .collect();
        let rank = dominant_eigenvalues.len();

        (dominant_eigenvalues, rank)
    }

    fn set_rho(&mut self, rho: DMatrix<f64>, label: &str) {
        let dm = DensityMatrix { rho };
        self.cognitive_state = CognitiveState::from_density_matrix(&dm, label.into(), None);
        self.record_history();
    }

    fn record_history(&mut self) {
        self.entropy_history.push(self.cognitive_state.entropy);
        self.purity_history.push(self.cognitive_state.purity);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__state.rs
