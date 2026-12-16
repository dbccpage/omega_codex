// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__trajectory.rs bytes=16946 sha256=eb376aaf7c359275f9ee5558f6369254b5a9f89d67f9c01cb4800a6bcd6e478f
//! Reasoning trajectory analysis on D(H) with quantum Fisher information geometry.
//!
//! Tracks a sequence of density matrices ρ₁ → ρ₂ → ρ₃ → ...
//! and computes inter-state distances, curvature, and collapse detection
//! using the quantum Fisher information (QFI) metric — the **true
//! Riemannian metric** on the manifold of density matrices.
//!
//! ```text
//! ds²_QFI = 4 · ds²_Bures
//! ```
//!
//! The Bures distance IS the geodesic distance from the QFI metric (up to
//! a factor of 2). So all our trajectory geometry is information geometry.
//!
//! # Diagnostics computed
//!
//! | Diagnostic | What it measures |
//! |---|---|
//! | step distances (trace, Bures) | local state change |
//! | QFI statistical speed | information-geometric velocity |
//! | geodesic curvature (Bures) | deviation from optimal path |
//! | purity drift | decoherence tracking |
//! | entropy drift | information flow |
//! | commutator magnitude | non-classicality of evolution |
//! | collapse detection | large discrete jumps |

use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::metrics::{quantum_fidelity, trace_distance};

// ============================================================================
// Trajectory
// ============================================================================

/// A sequence of reasoning states with inter-state geometry.
pub struct ReasoningTrajectory {
    /// The states in order.
    pub states: Vec<DensityMatrix>,
    /// Collapse threshold for trace distance (configurable).
    pub collapse_threshold: f64,
}

/// Summary of trajectory geometry.
pub struct TrajectoryAnalysis {
    /// Number of states in the trajectory.
    pub n_states: usize,

    // --- Stepwise distances ---
    /// Stepwise trace distances: D_tr(ρᵢ, ρᵢ₊₁).
    pub step_trace_distances: Vec<f64>,
    /// Stepwise Bures distances (computed from fidelity, no redundant work).
    pub step_bures_distances: Vec<f64>,
    /// Stepwise fidelities F(ρᵢ, ρᵢ₊₁).
    pub step_fidelities: Vec<f64>,

    // --- QFI statistical speed ---
    /// Stepwise QFI speed: ds_QFI = 2 · ds_Bures per step.
    ///
    /// This is the information-geometric velocity. Large speed means
    /// the state is changing rapidly in the most informative direction.
    pub step_qfi_speeds: Vec<f64>,
    /// Total QFI path length.
    pub qfi_path_length: f64,

    // --- Drift diagnostics ---
    /// Purity Tr(ρ²) at each state.
    pub purities: Vec<f64>,
    /// Von Neumann entropy S(ρ) at each state.
    pub entropies: Vec<f64>,
    /// Purity change per step.
    pub purity_drift: Vec<f64>,
    /// Entropy change per step.
    pub entropy_drift: Vec<f64>,

    // --- Non-classicality ---
    /// Commutator magnitude ‖[ρᵢ, ρᵢ₊₁]‖_F per step.
    ///
    /// Measures how non-commuting successive states are.
    /// Zero for classical (diagonal) evolution.
    pub commutator_magnitudes: Vec<f64>,

    // --- Endpoint geometry ---
    /// Total drift: D_tr(ρ₁, ρ_n).
    pub total_trace_drift: f64,
    pub total_bures_drift: f64,
    /// Sum of stepwise distances (path length).
    pub path_length_trace: f64,
    pub path_length_bures: f64,

    // --- Curvature ---
    /// Bures geodesic curvature: path_bures / total_bures.
    ///
    /// This is the TRUE geodesic curvature on D(H) via the QFI metric.
    /// = 1.0 for geodesic. > 1.0 for curved path.
    pub geodesic_curvature: f64,
    /// Trace-based curvature ratio (for backward compatibility).
    pub curvature_ratio: f64,

    // --- Collapse detection ---
    /// True if any step has trace distance > threshold.
    pub has_collapse: bool,
    /// Index of the largest single step.
    pub max_step_index: usize,
    pub max_step_distance: f64,
}

impl ReasoningTrajectory {
    /// Create a new trajectory from a sequence of states.
    pub fn new(states: Vec<DensityMatrix>) -> Self {
        ReasoningTrajectory {
            states,
            collapse_threshold: 0.5,
        }
    }

    /// Create with a custom collapse threshold.
    pub fn with_threshold(states: Vec<DensityMatrix>, threshold: f64) -> Self {
        ReasoningTrajectory {
            states,
            collapse_threshold: threshold,
        }
    }

    /// Push a new state onto the trajectory.
    pub fn push(&mut self, state: DensityMatrix) {
        self.states.push(state);
    }

    /// Number of states.
    pub fn len(&self) -> usize {
        self.states.len()
    }

    /// Check if trajectory is empty.
    pub fn is_empty(&self) -> bool {
        self.states.is_empty()
    }

    /// Full trajectory analysis with QFI geometry.
    pub fn analyze(&self) -> TrajectoryAnalysis {
        let n = self.states.len();

        if n < 2 {
            let purities: Vec<f64> = self.states.iter().map(|s| s.purity()).collect();
            let entropies: Vec<f64> = self
                .states
                .iter()
                .map(|s| s.von_neumann_entropy())
                .collect();
            return TrajectoryAnalysis {
                n_states: n,
                step_trace_distances: vec![],
                step_bures_distances: vec![],
                step_fidelities: vec![],
                step_qfi_speeds: vec![],
                qfi_path_length: 0.0,
                purities,
                entropies,
                purity_drift: vec![],
                entropy_drift: vec![],
                commutator_magnitudes: vec![],
                total_trace_drift: 0.0,
                total_bures_drift: 0.0,
                path_length_trace: 0.0,
                path_length_bures: 0.0,
                geodesic_curvature: 1.0,
                curvature_ratio: 1.0,
                has_collapse: false,
                max_step_index: 0,
                max_step_distance: 0.0,
            };
        }

        // Compute purity and entropy for each state
        let purities: Vec<f64> = self.states.iter().map(|s| s.purity()).collect();
        let entropies: Vec<f64> = self
            .states
            .iter()
            .map(|s| s.von_neumann_entropy())
            .collect();

        // Stepwise distances
        let mut step_trace = Vec::with_capacity(n - 1);
        let mut step_bures = Vec::with_capacity(n - 1);
        let mut step_fids = Vec::with_capacity(n - 1);
        let mut step_qfi = Vec::with_capacity(n - 1);
        let mut purity_drift = Vec::with_capacity(n - 1);
        let mut entropy_drift = Vec::with_capacity(n - 1);
        let mut commutators = Vec::with_capacity(n - 1);

        {
            let mut __iter = (0..n - 1).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let a = &self.states[i];
                        let b = &self.states[i + 1];

                        // Trace distance
                        step_trace.push(trace_distance(a, b));

                        // Fidelity (computed once, reused for Bures)
                        let f = quantum_fidelity(a, b);
                        step_fids.push(f);

                        // Bures distance from fidelity: D_B = √(2(1 - √F))
                        let bures = (2.0 * (1.0 - f.sqrt())).max(0.0).sqrt();
                        step_bures.push(bures);

                        // QFI speed: ds_QFI = 2 · ds_Bures
                        // (Bures distance = ½ × geodesic distance in QFI metric)
                        step_qfi.push(2.0 * bures);

                        // Purity and entropy drift
                        purity_drift.push(purities[i + 1] - purities[i]);
                        entropy_drift.push(entropies[i + 1] - entropies[i]);

                        // Commutator magnitude: ‖[ρ, σ]‖_F = ‖ρσ − σρ‖_F
                        commutators.push(commutator_frobenius(a, b));
                    }
                    None => break,
                }
            }
        }

        // Endpoints
        let total_trace = trace_distance(&self.states[0], &self.states[n - 1]);
        let f_total = quantum_fidelity(&self.states[0], &self.states[n - 1]);
        let total_bures = (2.0 * (1.0 - f_total.sqrt())).max(0.0).sqrt();

        // Path lengths
        let path_trace: f64 = step_trace.iter().sum();
        let path_bures: f64 = step_bures.iter().sum();
        let qfi_path: f64 = step_qfi.iter().sum();

        // Geodesic curvature (Bures = true geodesic on QFI manifold)
        let geodesic_curvature = if total_bures > 1e-10 {
            path_bures / total_bures
        } else {
            1.0
        };

        // Trace curvature (backward compat)
        let curvature_ratio = if total_trace > 1e-10 {
            path_trace / total_trace
        } else {
            1.0
        };

        // Collapse detection
        let has_collapse = step_trace.iter().any(|&d| d > self.collapse_threshold);

        // Largest step
        let (max_idx, &max_dist) = step_trace
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
            .unwrap_or((0, &0.0));

        TrajectoryAnalysis {
            n_states: n,
            step_trace_distances: step_trace,
            step_bures_distances: step_bures,
            step_fidelities: step_fids,
            step_qfi_speeds: step_qfi,
            qfi_path_length: qfi_path,
            purities,
            entropies,
            purity_drift,
            entropy_drift,
            commutator_magnitudes: commutators,
            total_trace_drift: total_trace,
            total_bures_drift: total_bures,
            path_length_trace: path_trace,
            path_length_bures: path_bures,
            geodesic_curvature,
            curvature_ratio,
            has_collapse,
            max_step_index: max_idx,
            max_step_distance: max_dist,
        }
    }
}

// ============================================================================
// Commutator magnitude
// ============================================================================

/// Compute ‖[ρ, σ]‖_F = ‖ρσ − σρ‖_F.
///
/// Frobenius norm of the commutator. Zero iff ρ and σ commute
/// (i.e., they share an eigenbasis — "classical" evolution).
fn commutator_frobenius(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let n = a.dim;
    assert_eq!(n, b.dim);

    // Compute ρσ − σρ directly, only accumulate norm²
    let mut norm_sq = 0.0f64;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    // (ρσ)_{ij} − (σρ)_{ij}
                                    let mut rs = C64::ZERO;
                                    let mut sr = C64::ZERO;
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    rs += a.data[i * n + k] * b.data[k * n + j];
                                                    sr += b.data[i * n + k] * a.data[k * n + j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    let comm = rs - sr;
                                    norm_sq += comm.norm_sq();
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    norm_sq.sqrt()
}

// ============================================================================
// Quantum Fisher Information
// ============================================================================

/// Compute the quantum Fisher information F_Q(ρ, A) for observable A.
///
/// F_Q(ρ, A) = 2 Σ_{i,j} (λ_i − λ_j)² / (λ_i + λ_j) · |⟨i|A|j⟩|²
///
/// where λ_i, |i⟩ are eigenvalues/vectors of ρ.
///
/// This is the curvature of the manifold at ρ in the direction A.
/// It determines the Cramér-Rao bound for parameter estimation.
///
/// Special cases:
/// - Pure state: F_Q = 4 Var(A) = 4(⟨A²⟩ − ⟨A⟩²)
/// - Maximally mixed: F_Q is minimized
pub fn quantum_fisher_information(rho: &DensityMatrix, observable: &DensityMatrix) -> f64 {
    assert_eq!(rho.dim, observable.dim);
    let n = rho.dim;

    if n == 0 {
        return 0.0;
    }

    // Eigendecompose ρ
    let (eigs, vecs) = rho.eigendecomposition();

    // Compute ⟨i|A|j⟩ in the eigenbasis
    // A_ij = Σ_{k,l} V_{ki}* · A_{kl} · V_{lj}
    let mut qfi = 0.0f64;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let lambda_i = eigs[i].max(0.0);

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let lambda_j = eigs[j].max(0.0);
                                    let denom = lambda_i + lambda_j;

                                    if denom < 1e-15 {
                                        continue;
                                    }

                                    // ⟨i|A|j⟩
                                    let mut a_ij = C64::ZERO;
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    let mut __iter = (0..n).into_iter();
                                                    loop {
                                                        match __iter.next() {
                                                            Some(l) => {
                                                                a_ij += vecs[k * n + i].conj()
                                                                    * observable.data[k * n + l]
                                                                    * vecs[l * n + j];
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }

                                    let numerator = (lambda_i - lambda_j) * (lambda_i - lambda_j);
                                    qfi += 2.0 * numerator / denom * a_ij.norm_sq();
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    qfi
}

/// Estimate the quantum Fisher information along a trajectory step.
///
/// For a discrete step ρ → σ, the "statistical speed" is:
///   v_QFI = 2 · arccos(√F(ρ,σ))
///
/// This is the Bures angle (true geodesic arc length on D(H)).
pub fn qfi_statistical_speed(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = quantum_fidelity(a, b);
    2.0 * f.sqrt().clamp(0.0, 1.0).acos()
}

/// Bures angle: θ = arccos(√F(ρ,σ)).
///
/// The true geodesic arc length on D(H) under the QFI metric.
/// Related to Bures distance by: D_B = √(2(1 − cos θ)).
pub fn bures_angle(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = quantum_fidelity(a, b);
    f.sqrt().clamp(0.0, 1.0).acos()
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__trajectory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__trajectory.rs bytes=11120 sha256=67caa83e1785a2d77b13c2cdda6c20302b00965d0ebb479e3be98fba38358c78

use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::metrics::{quantum_fidelity, trace_distance};

pub struct ReasoningTrajectory {
    pub states: Vec<DensityMatrix>,
    pub collapse_threshold: f64,
}

pub struct TrajectoryAnalysis {
    pub n_states: usize,

    pub step_trace_distances: Vec<f64>,
    pub step_bures_distances: Vec<f64>,
    pub step_fidelities: Vec<f64>,

    pub step_qfi_speeds: Vec<f64>,
    pub qfi_path_length: f64,

    pub purities: Vec<f64>,
    pub entropies: Vec<f64>,
    pub purity_drift: Vec<f64>,
    pub entropy_drift: Vec<f64>,

    pub commutator_magnitudes: Vec<f64>,

    pub total_trace_drift: f64,
    pub total_bures_drift: f64,
    pub path_length_trace: f64,
    pub path_length_bures: f64,

    pub geodesic_curvature: f64,
    pub curvature_ratio: f64,

    pub has_collapse: bool,
    pub max_step_index: usize,
    pub max_step_distance: f64,
}

impl ReasoningTrajectory {
    pub fn new(states: Vec<DensityMatrix>) -> Self {
        ReasoningTrajectory {
            states,
            collapse_threshold: 0.5,
        }
    }

    pub fn with_threshold(states: Vec<DensityMatrix>, threshold: f64) -> Self {
        ReasoningTrajectory {
            states,
            collapse_threshold: threshold,
        }
    }

    pub fn push(&mut self, state: DensityMatrix) {
        self.states.push(state);
    }

    pub fn len(&self) -> usize {
        self.states.len()
    }

    pub fn is_empty(&self) -> bool {
        self.states.is_empty()
    }

    pub fn analyze(&self) -> TrajectoryAnalysis {
        let n = self.states.len();

        if n < 2 {
            let purities: Vec<f64> = self.states.iter().map(|s| s.purity()).collect();
            let entropies: Vec<f64> = self
                .states
                .iter()
                .map(|s| s.von_neumann_entropy())
                .collect();
            return TrajectoryAnalysis {
                n_states: n,
                step_trace_distances: vec![],
                step_bures_distances: vec![],
                step_fidelities: vec![],
                step_qfi_speeds: vec![],
                qfi_path_length: 0.0,
                purities,
                entropies,
                purity_drift: vec![],
                entropy_drift: vec![],
                commutator_magnitudes: vec![],
                total_trace_drift: 0.0,
                total_bures_drift: 0.0,
                path_length_trace: 0.0,
                path_length_bures: 0.0,
                geodesic_curvature: 1.0,
                curvature_ratio: 1.0,
                has_collapse: false,
                max_step_index: 0,
                max_step_distance: 0.0,
            };
        }

        let purities: Vec<f64> = self.states.iter().map(|s| s.purity()).collect();
        let entropies: Vec<f64> = self
            .states
            .iter()
            .map(|s| s.von_neumann_entropy())
            .collect();

        let mut step_trace = Vec::with_capacity(n - 1);
        let mut step_bures = Vec::with_capacity(n - 1);
        let mut step_fids = Vec::with_capacity(n - 1);
        let mut step_qfi = Vec::with_capacity(n - 1);
        let mut purity_drift = Vec::with_capacity(n - 1);
        let mut entropy_drift = Vec::with_capacity(n - 1);
        let mut commutators = Vec::with_capacity(n - 1);

        {
            let mut __iter = (0..n - 1).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let a = &self.states[i];
                        let b = &self.states[i + 1];

                        step_trace.push(trace_distance(a, b));

                        let f = quantum_fidelity(a, b);
                        step_fids.push(f);

                        let bures = (2.0 * (1.0 - f.sqrt())).max(0.0).sqrt();
                        step_bures.push(bures);

                        step_qfi.push(2.0 * bures);

                        purity_drift.push(purities[i + 1] - purities[i]);
                        entropy_drift.push(entropies[i + 1] - entropies[i]);

                        commutators.push(commutator_frobenius(a, b));
                    }
                    None => break,
                }
            }
        }

        let total_trace = trace_distance(&self.states[0], &self.states[n - 1]);
        let f_total = quantum_fidelity(&self.states[0], &self.states[n - 1]);
        let total_bures = (2.0 * (1.0 - f_total.sqrt())).max(0.0).sqrt();

        let path_trace: f64 = step_trace.iter().sum();
        let path_bures: f64 = step_bures.iter().sum();
        let qfi_path: f64 = step_qfi.iter().sum();

        let geodesic_curvature = if total_bures > 1e-10 {
            path_bures / total_bures
        } else {
            1.0
        };

        let curvature_ratio = if total_trace > 1e-10 {
            path_trace / total_trace
        } else {
            1.0
        };

        let has_collapse = step_trace.iter().any(|&d| d > self.collapse_threshold);

        let (max_idx, &max_dist) = step_trace
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
            .unwrap_or((0, &0.0));

        TrajectoryAnalysis {
            n_states: n,
            step_trace_distances: step_trace,
            step_bures_distances: step_bures,
            step_fidelities: step_fids,
            step_qfi_speeds: step_qfi,
            qfi_path_length: qfi_path,
            purities,
            entropies,
            purity_drift,
            entropy_drift,
            commutator_magnitudes: commutators,
            total_trace_drift: total_trace,
            total_bures_drift: total_bures,
            path_length_trace: path_trace,
            path_length_bures: path_bures,
            geodesic_curvature,
            curvature_ratio,
            has_collapse,
            max_step_index: max_idx,
            max_step_distance: max_dist,
        }
    }
}

fn commutator_frobenius(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let n = a.dim;
    assert_eq!(n, b.dim);

    let mut norm_sq = 0.0f64;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut rs = C64::ZERO;
                                    let mut sr = C64::ZERO;
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    rs += a.data[i * n + k] * b.data[k * n + j];
                                                    sr += b.data[i * n + k] * a.data[k * n + j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    let comm = rs - sr;
                                    norm_sq += comm.norm_sq();
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    norm_sq.sqrt()
}

pub fn quantum_fisher_information(rho: &DensityMatrix, observable: &DensityMatrix) -> f64 {
    assert_eq!(rho.dim, observable.dim);
    let n = rho.dim;

    if n == 0 {
        return 0.0;
    }

    let (eigs, vecs) = rho.eigendecomposition();

    let mut qfi = 0.0f64;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let lambda_i = eigs[i].max(0.0);

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let lambda_j = eigs[j].max(0.0);
                                    let denom = lambda_i + lambda_j;

                                    if denom < 1e-15 {
                                        continue;
                                    }

                                    let mut a_ij = C64::ZERO;
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    let mut __iter = (0..n).into_iter();
                                                    loop {
                                                        match __iter.next() {
                                                            Some(l) => {
                                                                a_ij += vecs[k * n + i].conj()
                                                                    * observable.data[k * n + l]
                                                                    * vecs[l * n + j];
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }

                                    let numerator = (lambda_i - lambda_j) * (lambda_i - lambda_j);
                                    qfi += 2.0 * numerator / denom * a_ij.norm_sq();
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    qfi
}

pub fn qfi_statistical_speed(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = quantum_fidelity(a, b);
    2.0 * f.sqrt().clamp(0.0, 1.0).acos()
}

pub fn bures_angle(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = quantum_fidelity(a, b);
    f.sqrt().clamp(0.0, 1.0).acos()
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__trajectory.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__trajectory.rs bytes=1172 sha256=311d11f89dd0e77c60616d9e92d67f49afb636a2a67843dfe1fd99453174516f
//! Trajectory diagnostics.
//!
//! Signal-only. MUST NOT be used for candidate acceptance,
//! ranking, reward, pruning, or descent.
//!
//! Descent is governed only by Φ₁ and Ξ.

#[derive(Debug, Clone)]
pub struct TrajectoryDiagnostic {
    pub n_states: usize,

    pub step_trace_distances: Vec<f64>,
    pub step_bures_distances: Vec<f64>,
    pub step_fidelities: Vec<f64>,
    pub step_qfi_speeds: Vec<f64>,

    pub qfi_path_length: f64,

    pub purities: Vec<f64>,
    pub entropies: Vec<f64>,
    pub purity_drift: Vec<f64>,
    pub entropy_drift: Vec<f64>,

    pub commutator_magnitudes: Vec<f64>,

    pub total_trace_drift: f64,
    pub total_bures_drift: f64,
    pub path_length_trace: f64,
    pub path_length_bures: f64,

    pub geodesic_curvature: f64,
    pub curvature_ratio: f64,

    /// Diagnostic flag only. MUST NOT be used for acceptance,
    /// rejection, ranking, or branching.
    pub has_collapse: bool,

    pub max_step_index: usize,
    pub max_step_distance: f64,
}

#[deprecated(note = "Use TrajectoryDiagnostic; diagnostics only.")]
pub type TrajectoryAnalysis = TrajectoryDiagnostic;
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__trajectory.rs
