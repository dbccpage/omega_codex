// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__evolution.rs bytes=9250 sha256=4db4b00ce43da43c579f383991b5105116e7121843f1b1b9bfb1397e8f9881e2
//! Evolution operators for prompt density matrices.
//!
//! Three types of evolution:
//! 1. **Verdict-driven Kraus operators** — measurement backaction from LLM verdicts
//! 2. **Spectral diffusion** — heat flow on the fragment correlation graph
//! 3. **Quantum walk** — coherent exploration of fragment neighborhoods
//!
//! ```text
//! ρ ──verdict──→ Kraus update ──spectral──→ diffusion/walk ──normalize──→ ρ'
//! ```

use super::basis::PromptRealization;
use crate::omega_engine::omega_engine_curator::CuratorVerdict;
use nalgebra::DMatrix;

// ============================================================================
// Givens rotations (unitary operators)
// ============================================================================

/// Rotation toward a subspace: reinforces selected fragment indices.
///
/// Constructs an orthogonal matrix via paired Givens rotations.
/// Each selected index is paired with a non-selected index, and
/// amplitude is transferred by angle θ.
///
/// Note: Unitary evolution preserves the maximally mixed state
/// (U I/d Uᵀ = I/d). For verdict-driven evolution from maximally
/// mixed, use `apply_verdict_evolution` which adds non-unitary boost.
pub fn rotation_toward_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    let non_selected: Vec<usize> = (0..dim).filter(|i| !indices.contains(i)).collect();

    if non_selected.is_empty() || indices.is_empty() {
        return DMatrix::identity(dim, dim);
    }

    let mut u = DMatrix::identity(dim, dim);
    let cos_t = theta.cos();
    let sin_t = theta.sin();

    {
        let mut __iter = (non_selected.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((k, &non)) => {
                    let sel = indices[k % indices.len()];
                    if sel >= dim || non >= dim {
                        continue;
                    }
                    let mut g = DMatrix::identity(dim, dim);
                    g[(sel, sel)] = cos_t;
                    g[(sel, non)] = sin_t;
                    g[(non, sel)] = -sin_t;
                    g[(non, non)] = cos_t;
                    u = &g * &u;
                }
                None => break,
            }
        }
    }

    u
}

/// Rotation away from a subspace: penalizes selected fragment indices.
pub fn rotation_away_from_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    rotation_toward_subspace(indices, dim, -theta)
}

// ============================================================================
// Verdict → unitary mapping
// ============================================================================

/// Map a CuratorVerdict to a unitary operator on the fragment Hilbert space.
///
/// - Accept → rotate toward realized fragments (reinforce)
/// - Reject → rotate away (explore elsewhere)
/// - Superposition → identity (decoherence handled separately)
/// - TopologicallyIrreducible → identity (signals termination)
pub fn verdict_to_unitary(
    verdict: &CuratorVerdict,
    realization: &PromptRealization,
    dim: usize,
) -> DMatrix<f64> {
    match verdict {
        CuratorVerdict::Accept { .. } => {
            rotation_toward_subspace(&realization.included_fragments, dim, 0.1)
        }
        CuratorVerdict::Reject { .. } => rotation_away_from_subspace(
            &realization.included_fragments,
            dim,
            std::f64::consts::FRAC_PI_4,
        ),
        CuratorVerdict::Superposition { .. } => DMatrix::identity(dim, dim),
        CuratorVerdict::TopologicallyIrreducible { .. } => DMatrix::identity(dim, dim),
        CuratorVerdict::Deferred { .. } => DMatrix::identity(dim, dim),
        _ => DMatrix::identity(dim, dim),
    }
}

// ============================================================================
// Kraus verdict evolution (non-unitary, breaks out of maximally mixed)
// ============================================================================

/// Apply verdict-driven evolution via diagonal Kraus operator.
///
/// M = diag(√(1+b), ..., √(1−b), ...)
/// ρ' = M ρ M / Tr(M ρ M)
///
/// This is a valid quantum measurement channel. It breaks the
/// maximally mixed fixed point that unitary evolution preserves.
///
/// Returns the evolved density matrix (caller owns ρ history tracking).
pub fn kraus_verdict_evolution(
    rho: &DMatrix<f64>,
    selected_indices: &[usize],
    boost_strength: f64,
) -> DMatrix<f64> {
    let dim = rho.nrows();
    let boost = boost_strength.clamp(0.0, 0.5);

    let m_diag: Vec<f64> = (0..dim)
        .map(|i| {
            if selected_indices.contains(&i) {
                (1.0 + boost).sqrt()
            } else {
                (1.0 - boost).sqrt()
            }
        })
        .collect();

    // ρ'[i,j] = m_i · ρ[i,j] · m_j
    let mut evolved = rho.clone();
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                evolved[(i, j)] *= m_diag[i] * m_diag[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Renormalize
    let trace: f64 = (0..dim).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved /= trace;
    }

    evolved
}

/// Apply verdict-driven penalization via Kraus operator.
///
/// Inverse of `kraus_verdict_evolution`: scales selected DOWN, non-selected UP.
pub fn kraus_verdict_penalization(
    rho: &DMatrix<f64>,
    selected_indices: &[usize],
    penalty_strength: f64,
) -> DMatrix<f64> {
    let dim = rho.nrows();
    let penalty = penalty_strength.clamp(0.0, 0.5);

    let m_diag: Vec<f64> = (0..dim)
        .map(|i| {
            if selected_indices.contains(&i) {
                (1.0 - penalty).sqrt()
            } else {
                (1.0 + penalty).sqrt()
            }
        })
        .collect();

    let mut evolved = rho.clone();
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                evolved[(i, j)] *= m_diag[i] * m_diag[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let trace: f64 = (0..dim).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved /= trace;
    }

    evolved
}

// ============================================================================
// Decoherence channel
// ============================================================================

/// Apply decoherence: mix toward maximally mixed state.
///
/// ρ' = (1 − α) ρ + α I/d
///
/// Preserves trace and positive semidefiniteness for α ∈ [0, 1].
pub fn decoherence(rho: &DMatrix<f64>, mix_rate: f64) -> DMatrix<f64> {
    let mix = mix_rate.clamp(0.0, 1.0);
    let dim = rho.nrows();
    let identity_scaled = DMatrix::identity(dim, dim) / dim as f64;
    rho * (1.0 - mix) + &identity_scaled * mix
}

// ============================================================================
// Spectral sharpening (distillation)
// ============================================================================

/// Spectral sharpening: ρ' = ρ^p / Tr(ρ^p).
///
/// As p → ∞, collapses to dominant eigenvector.
/// This is the "distillation channel" for prompt recycling.
pub fn spectral_sharpen(rho: &DMatrix<f64>, power: f64) -> DMatrix<f64> {
    let dim = rho.nrows();
    let eig = nalgebra::SymmetricEigen::new(rho.clone());
    let n = eig.eigenvalues.len();

    let mut sharpened_diag = DMatrix::zeros(dim, dim);
    let mut trace = 0.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let lambda = eig.eigenvalues[k].max(0.0);
                    let lambda_p = if lambda > 1e-15 {
                        lambda.powf(power)
                    } else {
                        0.0
                    };
                    sharpened_diag[(k, k)] = lambda_p;
                    trace += lambda_p;
                }
                None => break,
            }
        }
    }

    let u = &eig.eigenvectors;
    if trace > 1e-15 {
        (u * &sharpened_diag * u.transpose()) / trace
    } else {
        DMatrix::identity(dim, dim) / dim as f64
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__evolution.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__evolution.rs bytes=5971 sha256=c273642dd9875caf4a6ee2a39fd544f4bf1d35825d1a14d827afff7ccfee724e

use super::basis::PromptRealization;
use crate::omega_engine::omega_engine_curator::CuratorVerdict;
use nalgebra::DMatrix;

pub fn rotation_toward_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    let non_selected: Vec<usize> = (0..dim).filter(|i| !indices.contains(i)).collect();

    if non_selected.is_empty() || indices.is_empty() {
        return DMatrix::identity(dim, dim);
    }

    let mut u = DMatrix::identity(dim, dim);
    let cos_t = theta.cos();
    let sin_t = theta.sin();

    {
        let mut __iter = (non_selected.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((k, &non)) => {
                    let sel = indices[k % indices.len()];
                    if sel >= dim || non >= dim {
                        continue;
                    }
                    let mut g = DMatrix::identity(dim, dim);
                    g[(sel, sel)] = cos_t;
                    g[(sel, non)] = sin_t;
                    g[(non, sel)] = -sin_t;
                    g[(non, non)] = cos_t;
                    u = &g * &u;
                }
                None => break,
            }
        }
    }

    u
}

pub fn rotation_away_from_subspace(indices: &[usize], dim: usize, theta: f64) -> DMatrix<f64> {
    rotation_toward_subspace(indices, dim, -theta)
}

pub fn verdict_to_unitary(
    verdict: &CuratorVerdict,
    realization: &PromptRealization,
    dim: usize,
) -> DMatrix<f64> {
    match verdict {
        CuratorVerdict::Accept { .. } => {
            rotation_toward_subspace(&realization.included_fragments, dim, 0.1)
        }
        CuratorVerdict::Reject { .. } => rotation_away_from_subspace(
            &realization.included_fragments,
            dim,
            std::f64::consts::FRAC_PI_4,
        ),
        CuratorVerdict::Superposition { .. } => DMatrix::identity(dim, dim),
        CuratorVerdict::TopologicallyIrreducible { .. } => DMatrix::identity(dim, dim),
        CuratorVerdict::Deferred { .. } => DMatrix::identity(dim, dim),
        _ => DMatrix::identity(dim, dim),
    }
}

pub fn kraus_verdict_evolution(
    rho: &DMatrix<f64>,
    selected_indices: &[usize],
    boost_strength: f64,
) -> DMatrix<f64> {
    let dim = rho.nrows();
    let boost = boost_strength.clamp(0.0, 0.5);

    let m_diag: Vec<f64> = (0..dim)
        .map(|i| {
            if selected_indices.contains(&i) {
                (1.0 + boost).sqrt()
            } else {
                (1.0 - boost).sqrt()
            }
        })
        .collect();

    let mut evolved = rho.clone();
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                evolved[(i, j)] *= m_diag[i] * m_diag[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let trace: f64 = (0..dim).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved /= trace;
    }

    evolved
}

pub fn kraus_verdict_penalization(
    rho: &DMatrix<f64>,
    selected_indices: &[usize],
    penalty_strength: f64,
) -> DMatrix<f64> {
    let dim = rho.nrows();
    let penalty = penalty_strength.clamp(0.0, 0.5);

    let m_diag: Vec<f64> = (0..dim)
        .map(|i| {
            if selected_indices.contains(&i) {
                (1.0 - penalty).sqrt()
            } else {
                (1.0 + penalty).sqrt()
            }
        })
        .collect();

    let mut evolved = rho.clone();
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                evolved[(i, j)] *= m_diag[i] * m_diag[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let trace: f64 = (0..dim).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved /= trace;
    }

    evolved
}

pub fn decoherence(rho: &DMatrix<f64>, mix_rate: f64) -> DMatrix<f64> {
    let mix = mix_rate.clamp(0.0, 1.0);
    let dim = rho.nrows();
    let identity_scaled = DMatrix::identity(dim, dim) / dim as f64;
    rho * (1.0 - mix) + &identity_scaled * mix
}

pub fn spectral_sharpen(rho: &DMatrix<f64>, power: f64) -> DMatrix<f64> {
    let dim = rho.nrows();
    let eig = nalgebra::SymmetricEigen::new(rho.clone());
    let n = eig.eigenvalues.len();

    let mut sharpened_diag = DMatrix::zeros(dim, dim);
    let mut trace = 0.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let lambda = eig.eigenvalues[k].max(0.0);
                    let lambda_p = if lambda > 1e-15 {
                        lambda.powf(power)
                    } else {
                        0.0
                    };
                    sharpened_diag[(k, k)] = lambda_p;
                    trace += lambda_p;
                }
                None => break,
            }
        }
    }

    let u = &eig.eigenvectors;
    if trace > 1e-15 {
        (u * &sharpened_diag * u.transpose()) / trace
    } else {
        DMatrix::identity(dim, dim) / dim as f64
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__evolution.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__evolution.rs bytes=1717 sha256=001c1b670f6e2a74bd9fc6a103a1a04ebe5a6a0157077abfe5a3d8d596de1fe6
use super::monoidal::{CMatrix, C64};
use super::project::ProjectNormalized;

fn mat_to_vec(mat: &CMatrix) -> nalgebra::DVector<C64> {
    let d = mat.nrows();
    let mut v = nalgebra::DVector::zeros(d * d);
    for j in 0..d {
        for i in 0..d {
            v[i + j * d] = mat[(i, j)];
        }
    }
    v
}

fn vec_to_mat(vec: &nalgebra::DVector<C64>, d: usize) -> CMatrix {
    let mut mat = CMatrix::zeros(d, d);
    for j in 0..d {
        for i in 0..d {
            mat[(i, j)] = vec[i + j * d];
        }
    }
    mat
}

pub trait Step<A> {
    fn step(&self, a: &A) -> A;
}

pub trait Iterate<A>: Step<A> {
    fn iterate(&self, init: A, steps: usize) -> A
    where
        A: Clone,
    {
        (0..steps).fold(init, |state, _| self.step(&state))
    }

    fn trajectory(&self, init: A, steps: usize) -> Trajectory<A>
    where
        A: Clone,
    {
        let states = (0..steps)
            .scan(init, |state, _| {
                let current = state.clone();
                *state = self.step(state);
                Some(current)
            })
            .collect();

        Trajectory { states }
    }
}

impl<T, A> Iterate<A> for T where T: Step<A> {}

pub struct LiouvillianEvolution {
    pub generator: CMatrix,
    pub dt: f64,
}

impl Step<CMatrix> for LiouvillianEvolution {
    fn step(&self, rho: &CMatrix) -> CMatrix {
        let d = rho.nrows();
        let rho_vec = mat_to_vec(rho);
        let exp_l = self.generator.map(|z| z * self.dt).exp();
        let next = vec_to_mat(&(exp_l * rho_vec), d);
        next.project_normalized()
    }
}

pub struct Trajectory<A> {
    pub states: Vec<A>,
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__evolution.rs
