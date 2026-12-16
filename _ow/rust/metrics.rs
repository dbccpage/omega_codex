// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__metrics.rs bytes=14679 sha256=38eaab9a4677e23e1240e5b2ac7a7ef4e4a59c6411e9ab4242bb19e60e5b2230
//! Quantum information metrics on D(H).
//!
//! Distances between density matrices define a **geometry on reasoning space**.
//! Each metric captures different aspects of how two reasoning states differ.
//!
//! ```text
//! ρ₁ ——D(ρ₁,ρ₂)——> ρ₂
//! ```
//!
//! | Metric | Formula | Interpretation |
//! |--------|---------|----------------|
//! | Trace distance | ½‖ρ-σ‖₁ | Optimal distinguishability |
//! | Bures distance | √(2(1-√F)) | Geometry of information manifold |
//! | Relative entropy | Tr(ρ(ln ρ - ln σ)) | Surprise / anomaly detection |

use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::eigensolver::{hybrid_eigen_full, hybrid_eigenvalues};

// ============================================================================
// Trait: QuantumMetric
// ============================================================================

/// A distance function on the space of density matrices.
///
/// Implementations must satisfy:
/// - D(ρ, ρ) = 0
/// - D(ρ, σ) ≥ 0
///
/// True metrics also satisfy triangle inequality; relative entropy does not
/// (it is a divergence, not a metric), but is included for practical utility.
pub trait QuantumMetric {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64;
}

// ============================================================================
// Trace Distance: D_tr(ρ,σ) = ½ ‖ρ-σ‖₁
// ============================================================================

/// Trace distance — optimal single-shot distinguishability.
///
/// D_tr(ρ,σ) = ½ Σᵢ |λᵢ(ρ-σ)|
///
/// where λᵢ are eigenvalues of the Hermitian matrix (ρ-σ).
/// Range: [0, 1]. Zero iff ρ = σ.
pub struct TraceDistance;

impl QuantumMetric for TraceDistance {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        assert_eq!(a.dim, b.dim, "density matrices must have same dimension");
        let n = a.dim;

        // Compute Δ = ρ - σ (Hermitian since both ρ, σ are Hermitian)
        let mut diff = vec![C64::ZERO; n * n];
        {
            let mut __iter = (0..n * n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        diff[i] = a.data[i] - b.data[i];
                    }
                    None => break,
                }
            }
        }

        // Eigenvalues of Hermitian Δ → singular values = |λᵢ|
        let eigs = hybrid_eigenvalues(&mut diff, n);

        // D_tr = ½ Σ |λᵢ|
        0.5 * eigs.iter().map(|e| e.abs()).sum::<f64>()
    }
}

// ============================================================================
// Quantum Fidelity: F(ρ,σ) = (Tr √(√ρ σ √ρ))²
// ============================================================================

/// Compute quantum fidelity F(ρ,σ) = (Tr √(√ρ · σ · √ρ))².
///
/// Range: [0, 1]. F = 1 iff ρ = σ.
///
/// Implementation uses eigendecomposition:
/// 1. Diagonalize ρ = V Λ V†
/// 2. Compute √ρ = V √Λ V†
/// 3. Form M = √ρ · σ · √ρ
/// 4. F = (Σ √eigenvalues(M))²
pub fn quantum_fidelity(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    assert_eq!(a.dim, b.dim);
    let n = a.dim;

    if n == 0 {
        return 1.0;
    }

    // Step 1: Eigendecompose ρ = V Λ V†
    let (eigs_a, vecs_a) = {
        let mut work = a.data.clone();
        hybrid_eigen_full(&mut work, n)
    };

    // Step 2: Build √ρ = V √Λ V†
    let sqrt_a = build_sqrt_from_eigen(&eigs_a, &vecs_a, n);

    // Step 3: M = √ρ · σ · √ρ
    let m = mat_mul_triple(&sqrt_a, &b.data, &sqrt_a, n);

    // Step 4: Eigenvalues of M, then F = (Σ √λᵢ)²
    let mut m_work = m;
    let eigs_m = hybrid_eigenvalues(&mut m_work, n);

    let sum_sqrt: f64 = eigs_m.iter().map(|&e| e.max(0.0).sqrt()).sum();
    let f = sum_sqrt * sum_sqrt;

    // Clamp to [0, 1] for numerical safety
    f.clamp(0.0, 1.0)
}

// ============================================================================
// Bures Distance: D_B(ρ,σ) = √(2(1 - √F(ρ,σ)))
// ============================================================================

/// Bures distance — the natural Riemannian distance on D(H).
///
/// D_B(ρ,σ) = √(2(1 - √F(ρ,σ)))
///
/// This is the geodesic distance on the quantum information manifold.
/// Related to quantum Fisher information. Range: [0, √2].
pub struct BuresDistance;

impl QuantumMetric for BuresDistance {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        let f = quantum_fidelity(a, b);
        (2.0 * (1.0 - f.sqrt())).max(0.0).sqrt()
    }
}

// ============================================================================
// Quantum Relative Entropy: S(ρ‖σ) = Tr(ρ(ln ρ - ln σ))
// ============================================================================

/// Quantum relative entropy (Kullback-Leibler divergence).
///
/// S(ρ‖σ) = Tr(ρ(ln ρ - ln σ))
///
/// **Not a true metric** (asymmetric, no triangle inequality).
/// But critical for anomaly detection: measures how surprising ρ
/// would be if σ were expected.
///
/// Returns `f64::INFINITY` if supp(ρ) ⊄ supp(σ) (σ has zero eigenvalue
/// where ρ does not).
pub struct RelativeEntropy;

impl QuantumMetric for RelativeEntropy {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        assert_eq!(a.dim, b.dim);
        let n = a.dim;

        if n == 0 {
            return 0.0;
        }

        // Eigendecompose both
        let (eigs_a, vecs_a) = {
            let mut work = a.data.clone();
            hybrid_eigen_full(&mut work, n)
        };
        let (eigs_b, vecs_b) = {
            let mut work = b.data.clone();
            hybrid_eigen_full(&mut work, n)
        };

        // Compute ln ρ and ln σ in their eigenbases, then transform
        // S(ρ‖σ) = Σᵢⱼ |⟨vᵢ|wⱼ⟩|² · pᵢ · (ln pᵢ - ln qⱼ)
        // where ρ = Σ pᵢ |vᵢ⟩⟨vᵢ|, σ = Σ qⱼ |wⱼ⟩⟨wⱼ|

        let eps = 1e-30;
        let mut s = 0.0f64;

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let p_i = eigs_a[i].max(0.0);
                        if p_i < eps {
                            continue; // zero eigenvalue of ρ contributes 0
                        }

                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let q_j = eigs_b[j].max(0.0);

                                        // |⟨vᵢ|wⱼ⟩|² — overlap between eigenvectors
                                        let mut overlap = C64::ZERO;
                                        {
                                            let mut __iter = (0..n).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(k) => {
                                                        overlap += vecs_a[k * n + i].conj()
                                                            * vecs_b[k * n + j];
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        let overlap_sq = overlap.norm_sq();

                                        if overlap_sq < eps {
                                            continue;
                                        }

                                        if q_j < eps {
                                            // supp(ρ) ⊄ supp(σ) → infinite divergence
                                            return f64::INFINITY;
                                        }

                                        s += overlap_sq * p_i * (p_i.ln() - q_j.ln());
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

        s.max(0.0) // Clamp numerical noise
    }
}

// ============================================================================
// Convenience functions (non-trait, for PyO3 and direct use)
// ============================================================================

/// Trace distance between two density matrices.
pub fn trace_distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    TraceDistance::distance(a, b)
}

/// Bures distance between two density matrices.
pub fn bures_distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    BuresDistance::distance(a, b)
}

/// Quantum relative entropy S(ρ‖σ).
pub fn relative_entropy(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    RelativeEntropy::distance(a, b)
}

// ============================================================================
// Internal helpers
// ============================================================================

/// Build √M from its eigendecomposition: √M = V √Λ V†
fn build_sqrt_from_eigen(eigs: &[f64], vecs: &[C64], n: usize) -> Vec<C64> {
    let mut result = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let sqrt_lam = eigs[col].max(0.0).sqrt();
                    if sqrt_lam < 1e-15 {
                        continue;
                    }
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
                                                    // (V √Λ V†)_{ij} += √λ_k · V_{ik} · V_{jk}*
                                                    result[i * n + j] += (vecs[i * n + col]
                                                        * vecs[j * n + col].conj())
                                                    .scale(sqrt_lam);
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
                }
                None => break,
            }
        }
    }
    result
}

/// Matrix multiplication A · B · C for n×n complex matrices (all row-major).
fn mat_mul_triple(a: &[C64], b: &[C64], c: &[C64], n: usize) -> Vec<C64> {
    // tmp = A · B
    let mut tmp = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut s = C64::ZERO;
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                s += a[i * n + k] * b[k * n + j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                tmp[i * n + j] = s;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    // result = tmp · C
    let mut result = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut s = C64::ZERO;
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                s += tmp[i * n + k] * c[k * n + j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                result[i * n + j] = s;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;

    #[test]
    fn test_quantum_fidelity_self() {
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::ONE;
        let fid = quantum_fidelity(&dm, &dm);
        assert!((fid - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__metrics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__metrics.rs bytes=9787 sha256=219cc05567644313905f8e2cfc8bd4bcc514ece7d31d2e35f6c408c3cb09bac9

use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::eigensolver::{hybrid_eigen_full, hybrid_eigenvalues};

pub trait QuantumMetric {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64;
}

pub struct TraceDistance;

impl QuantumMetric for TraceDistance {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        assert_eq!(a.dim, b.dim, "density matrices must have same dimension");
        let n = a.dim;

        let mut diff = vec![C64::ZERO; n * n];
        {
            let mut __iter = (0..n * n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        diff[i] = a.data[i] - b.data[i];
                    }
                    None => break,
                }
            }
        }

        let eigs = hybrid_eigenvalues(&mut diff, n);

        0.5 * eigs.iter().map(|e| e.abs()).sum::<f64>()
    }
}

pub fn quantum_fidelity(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    assert_eq!(a.dim, b.dim);
    let n = a.dim;

    if n == 0 {
        return 1.0;
    }

    let (eigs_a, vecs_a) = {
        let mut work = a.data.clone();
        hybrid_eigen_full(&mut work, n)
    };

    let sqrt_a = build_sqrt_from_eigen(&eigs_a, &vecs_a, n);

    let m = mat_mul_triple(&sqrt_a, &b.data, &sqrt_a, n);

    let mut m_work = m;
    let eigs_m = hybrid_eigenvalues(&mut m_work, n);

    let sum_sqrt: f64 = eigs_m.iter().map(|&e| e.max(0.0).sqrt()).sum();
    let f = sum_sqrt * sum_sqrt;

    f.clamp(0.0, 1.0)
}

pub struct BuresDistance;

impl QuantumMetric for BuresDistance {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        let f = quantum_fidelity(a, b);
        (2.0 * (1.0 - f.sqrt())).max(0.0).sqrt()
    }
}

pub struct RelativeEntropy;

impl QuantumMetric for RelativeEntropy {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        assert_eq!(a.dim, b.dim);
        let n = a.dim;

        if n == 0 {
            return 0.0;
        }

        let (eigs_a, vecs_a) = {
            let mut work = a.data.clone();
            hybrid_eigen_full(&mut work, n)
        };
        let (eigs_b, vecs_b) = {
            let mut work = b.data.clone();
            hybrid_eigen_full(&mut work, n)
        };

        let eps = 1e-30;
        let mut s = 0.0f64;

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let p_i = eigs_a[i].max(0.0);
                        if p_i < eps {
                            continue; // zero eigenvalue of ρ contributes 0
                        }

                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let q_j = eigs_b[j].max(0.0);

                                        let mut overlap = C64::ZERO;
                                        {
                                            let mut __iter = (0..n).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(k) => {
                                                        overlap += vecs_a[k * n + i].conj()
                                                            * vecs_b[k * n + j];
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        let overlap_sq = overlap.norm_sq();

                                        if overlap_sq < eps {
                                            continue;
                                        }

                                        if q_j < eps {
                                            return f64::INFINITY;
                                        }

                                        s += overlap_sq * p_i * (p_i.ln() - q_j.ln());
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

        s.max(0.0) // Clamp numerical noise
    }
}

pub fn trace_distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    TraceDistance::distance(a, b)
}

pub fn bures_distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    BuresDistance::distance(a, b)
}

pub fn relative_entropy(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    RelativeEntropy::distance(a, b)
}

fn build_sqrt_from_eigen(eigs: &[f64], vecs: &[C64], n: usize) -> Vec<C64> {
    let mut result = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let sqrt_lam = eigs[col].max(0.0).sqrt();
                    if sqrt_lam < 1e-15 {
                        continue;
                    }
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
                                                    result[i * n + j] += (vecs[i * n + col]
                                                        * vecs[j * n + col].conj())
                                                    .scale(sqrt_lam);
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
                }
                None => break,
            }
        }
    }
    result
}

fn mat_mul_triple(a: &[C64], b: &[C64], c: &[C64], n: usize) -> Vec<C64> {
    let mut tmp = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut s = C64::ZERO;
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                s += a[i * n + k] * b[k * n + j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                tmp[i * n + j] = s;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let mut result = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut s = C64::ZERO;
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                s += tmp[i * n + k] * c[k * n + j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                result[i * n + j] = s;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;

    #[test]
    fn test_quantum_fidelity_self() {
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::ONE;
        let fid = quantum_fidelity(&dm, &dm);
        assert!((fid - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__metrics.rs
