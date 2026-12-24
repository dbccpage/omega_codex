//! --- yaml
//! title: sbe
//! file_name: sbe.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/sbe.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! # Symmetry Breaking Engine (SBE) — Density Matrix Pipeline
//!
//! Quantum state representation via density matrices with exact physical
//! observables. No mock embeddings, no fake entropy.
//!
//! A density matrix ρ on an n-dimensional Hilbert space satisfies:
//! - Hermitian: ρ† = ρ
//! - Unit trace: Tr(ρ) = 1
//! - Positive semidefinite: all eigenvalues ≥ 0
//!
//! Physical observables:
//! - **Von Neumann entropy**: S(ρ) = -Tr(ρ ln ρ) = -Σᵢ λᵢ ln λᵢ
//! - **Purity**: Tr(ρ²) ∈ [1/d, 1]. Pure ↔ 1, maximally mixed ↔ 1/d.
//! - **l₁-coherence**: Σ_{i≠j} |ρ_{ij}|. Zero for classical mixtures.
//! - **Entanglement entropy**: S(Tr_B(ρ)) for bipartite states.
//!
//! Eigenvalues computed via Jacobi iteration for Hermitian matrices.

use pyo3::prelude::*;

// ============================================================================
// Complex arithmetic
// ============================================================================

/// Complex number with f64 components.
#[derive(Clone, Copy, Debug)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    pub const ONE: C64 = C64 { re: 1.0, im: 0.0 };

    pub fn new(re: f64, im: f64) -> Self { C64 { re, im } }
    pub fn real(r: f64) -> Self { C64 { re: r, im: 0.0 } }
    pub fn conj(self) -> Self { C64 { re: self.re, im: -self.im } }
    pub fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }
    pub fn norm(self) -> f64 { self.norm_sq().sqrt() }
    pub fn scale(self, s: f64) -> Self { C64 { re: self.re * s, im: self.im * s } }
}

impl std::ops::Add for C64 {
    type Output = C64;
    fn add(self, rhs: C64) -> C64 { C64 { re: self.re + rhs.re, im: self.im + rhs.im } }
}
impl std::ops::Sub for C64 {
    type Output = C64;
    fn sub(self, rhs: C64) -> C64 { C64 { re: self.re - rhs.re, im: self.im - rhs.im } }
}
impl std::ops::Mul for C64 {
    type Output = C64;
    fn mul(self, rhs: C64) -> C64 {
        C64 {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}
impl std::ops::AddAssign for C64 {
    fn add_assign(&mut self, rhs: C64) { self.re += rhs.re; self.im += rhs.im; }
}

// ============================================================================
// Density Matrix
// ============================================================================

/// Density matrix ρ for an n-dimensional Hilbert space.
///
/// Row-major storage: `data[i * dim + j]` = ρ_{ij}.
#[derive(Clone, Debug)]
pub struct DensityMatrix {
    pub dim: usize,
    pub data: Vec<C64>,
}

impl DensityMatrix {
    // --- Constructors ---

    /// Pure state |ψ⟩⟨ψ| from a state vector (auto-normalized).
    pub fn pure(psi: &[C64]) -> Self {
        let dim = psi.len();
        assert!(dim > 0, "state vector must be non-empty");
        let norm2: f64 = psi.iter().map(|c| c.norm_sq()).sum();
        assert!(norm2 > 1e-30, "state vector must be non-zero");
        let inv_norm = 1.0 / norm2.sqrt();

        let mut data = vec![C64::ZERO; dim * dim];
        for i in 0..dim {
            for j in 0..dim {
                // ρ_{ij} = ψ_i · ψ_j*  (outer product, normalized)
                data[i * dim + j] = psi[i].scale(inv_norm) * psi[j].conj().scale(inv_norm);
            }
        }
        DensityMatrix { dim, data }
    }

    /// Maximally mixed state I/d.
    pub fn maximally_mixed(dim: usize) -> Self {
        assert!(dim > 0);
        let mut data = vec![C64::ZERO; dim * dim];
        let p = 1.0 / dim as f64;
        for i in 0..dim {
            data[i * dim + i] = C64::real(p);
        }
        DensityMatrix { dim, data }
    }

    /// Diagonal state from a probability distribution (auto-normalized).
    pub fn from_probabilities(probs: &[f64]) -> Self {
        let dim = probs.len();
        assert!(dim > 0);
        let sum: f64 = probs.iter().sum();
        assert!(sum > 1e-30, "probabilities must sum to > 0");

        let mut data = vec![C64::ZERO; dim * dim];
        for i in 0..dim {
            data[i * dim + i] = C64::real(probs[i] / sum);
        }
        DensityMatrix { dim, data }
    }

    /// Single-qubit state from Bloch vector (rₓ, rᵧ, r_z).
    /// ρ = (I + r·σ) / 2. Requires |r| ≤ 1.
    pub fn from_bloch(r: [f64; 3]) -> Self {
        let norm2 = r[0] * r[0] + r[1] * r[1] + r[2] * r[2];
        assert!(norm2 <= 1.0 + 1e-10, "|r| must be ≤ 1, got {:.6}", norm2.sqrt());

        // ρ = [[(1+rz)/2,   (rx - i·ry)/2],
        //      [(rx + i·ry)/2, (1-rz)/2    ]]
        let data = vec![
            C64::real((1.0 + r[2]) / 2.0),
            C64::new(r[0] / 2.0, -r[1] / 2.0),
            C64::new(r[0] / 2.0, r[1] / 2.0),
            C64::real((1.0 - r[2]) / 2.0),
        ];
        DensityMatrix { dim: 2, data }
    }

    /// Thermal state ρ = exp(-βH) / Z for a diagonal Hamiltonian.
    pub fn thermal(energies: &[f64], beta: f64) -> Self {
        let dim = energies.len();
        assert!(dim > 0);
        let e_min = energies.iter().cloned().fold(f64::INFINITY, f64::min);
        let boltzmann: Vec<f64> = energies.iter()
            .map(|e| (-beta * (e - e_min)).exp())
            .collect();
        let z: f64 = boltzmann.iter().sum();

        let mut data = vec![C64::ZERO; dim * dim];
        for i in 0..dim {
            data[i * dim + i] = C64::real(boltzmann[i] / z);
        }
        DensityMatrix { dim, data }
    }

    /// Construct from raw data. Enforces Hermiticity and unit trace.
    pub fn from_hermitian(dim: usize, mut data: Vec<C64>) -> Self {
        assert_eq!(data.len(), dim * dim);
        // Symmetrize: ρ = (M + M†) / 2
        for i in 0..dim {
            for j in (i + 1)..dim {
                let avg = (data[i * dim + j] + data[j * dim + i].conj()).scale(0.5);
                data[i * dim + j] = avg;
                data[j * dim + i] = avg.conj();
            }
            data[i * dim + i].im = 0.0;
        }
        // Normalize trace
        let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
        assert!(tr > 1e-30, "trace must be positive");
        for x in &mut data {
            *x = x.scale(1.0 / tr);
        }
        DensityMatrix { dim, data }
    }

    // --- Access ---

    pub fn get(&self, i: usize, j: usize) -> C64 {
        self.data[i * self.dim + j]
    }

    // --- Physical Observables ---

    /// Trace: Σᵢ ρ_{ii}. Should be 1.0 for valid states.
    pub fn trace(&self) -> f64 {
        (0..self.dim).map(|i| self.data[i * self.dim + i].re).sum()
    }

    /// Purity: Tr(ρ²) ∈ [1/d, 1].
    pub fn purity(&self) -> f64 {
        // Tr(ρ²) = Σ_{ij} |ρ_{ij}|²
        self.data.iter().map(|c| c.norm_sq()).sum()
    }

    /// Von Neumann entropy S(ρ) = -Σᵢ λᵢ ln λᵢ (nats).
    pub fn von_neumann_entropy(&self) -> f64 {
        let eigenvalues = self.eigenvalues();
        let mut s = 0.0f64;
        for &lam in &eigenvalues {
            if lam > 1e-15 {
                s -= lam * lam.ln();
            }
        }
        s
    }

    /// Von Neumann entropy in bits.
    pub fn entropy_bits(&self) -> f64 {
        self.von_neumann_entropy() / std::f64::consts::LN_2
    }

    /// l₁-norm of coherence: Σ_{i≠j} |ρ_{ij}|.
    pub fn l1_coherence(&self) -> f64 {
        let mut sum = 0.0f64;
        for i in 0..self.dim {
            for j in 0..self.dim {
                if i != j {
                    sum += self.data[i * self.dim + j].norm();
                }
            }
        }
        sum
    }

    /// Expectation value Tr(ρ · O).
    pub fn expectation(&self, observable: &DensityMatrix) -> C64 {
        assert_eq!(self.dim, observable.dim);
        let n = self.dim;
        let mut sum = C64::ZERO;
        for i in 0..n {
            for k in 0..n {
                sum += self.data[i * n + k] * observable.data[k * n + i];
            }
        }
        sum
    }

    /// Bloch vector for a single qubit (dim=2).
    pub fn bloch_vector(&self) -> Option<[f64; 3]> {
        if self.dim != 2 { return None; }
        Some([
            2.0 * self.data[2].re,                     // rₓ = 2·Re(ρ₁₀)
            2.0 * self.data[2].im,                     // rᵧ = 2·Im(ρ₁₀)
            self.data[0].re - self.data[3].re,         // r_z = ρ₀₀ - ρ₁₁
        ])
    }

    /// Eigenvalues of ρ (real, sorted descending).
    pub fn eigenvalues(&self) -> Vec<f64> {
        let mut work = self.data.clone();
        jacobi_eigenvalues(&mut work, self.dim)
    }

    /// Validity check: Hermitian, Tr ≈ 1, eigenvalues ≥ 0.
    pub fn is_valid(&self) -> bool {
        if (self.trace() - 1.0).abs() > 1e-10 { return false; }
        for i in 0..self.dim {
            for j in (i + 1)..self.dim {
                let diff = self.data[i * self.dim + j] - self.data[j * self.dim + i].conj();
                if diff.norm() > 1e-10 { return false; }
            }
        }
        self.eigenvalues().iter().all(|&e| e > -1e-10)
    }

    // --- Subsystem Operations ---

    /// Tensor product ρ_A ⊗ ρ_B.
    pub fn tensor_product(&self, other: &DensityMatrix) -> DensityMatrix {
        let da = self.dim;
        let db = other.dim;
        let dim = da * db;
        let mut data = vec![C64::ZERO; dim * dim];
        for ia in 0..da {
            for ja in 0..da {
                for ib in 0..db {
                    for jb in 0..db {
                        data[(ia * db + ib) * dim + (ja * db + jb)] =
                            self.data[ia * da + ja] * other.data[ib * db + jb];
                    }
                }
            }
        }
        DensityMatrix { dim, data }
    }

    /// Partial trace over subsystem B. Dimensions: d_A × d_B = self.dim.
    pub fn partial_trace_b(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let mut data = vec![C64::ZERO; dim_a * dim_a];
        for ia in 0..dim_a {
            for ja in 0..dim_a {
                let mut sum = C64::ZERO;
                for k in 0..dim_b {
                    sum += self.data[(ia * dim_b + k) * self.dim + (ja * dim_b + k)];
                }
                data[ia * dim_a + ja] = sum;
            }
        }
        DensityMatrix { dim: dim_a, data }
    }

    /// Partial trace over subsystem A.
    pub fn partial_trace_a(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let mut data = vec![C64::ZERO; dim_b * dim_b];
        for ib in 0..dim_b {
            for jb in 0..dim_b {
                let mut sum = C64::ZERO;
                for k in 0..dim_a {
                    sum += self.data[(k * dim_b + ib) * self.dim + (k * dim_b + jb)];
                }
                data[ib * dim_b + jb] = sum;
            }
        }
        DensityMatrix { dim: dim_b, data }
    }

    /// Entanglement entropy: S(Tr_B(ρ)).
    pub fn entanglement_entropy(&self, dim_a: usize, dim_b: usize) -> f64 {
        self.partial_trace_b(dim_a, dim_b).von_neumann_entropy()
    }

    // --- Evolution ---

    /// Unitary evolution: ρ' = U ρ U†. U is row-major dim×dim.
    pub fn evolve(&self, u: &[C64]) -> DensityMatrix {
        let n = self.dim;
        assert_eq!(u.len(), n * n);

        // tmp = U · ρ
        let mut tmp = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s += u[i * n + k] * self.data[k * n + j];
                }
                tmp[i * n + j] = s;
            }
        }
        // result = tmp · U†
        let mut data = vec![C64::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s += tmp[i * n + k] * u[j * n + k].conj();
                }
                data[i * n + j] = s;
            }
        }
        DensityMatrix { dim: n, data }
    }

    /// Measurement probability: ⟨ψ|ρ|ψ⟩ for projector |ψ⟩⟨ψ|.
    pub fn measurement_probability(&self, state: &[C64]) -> f64 {
        assert_eq!(state.len(), self.dim);
        let norm2: f64 = state.iter().map(|c| c.norm_sq()).sum();
        let inv_norm = if norm2 > 1e-30 { 1.0 / norm2 } else { 1.0 };

        let mut sum = C64::ZERO;
        for i in 0..self.dim {
            for j in 0..self.dim {
                sum += state[i].conj() * self.data[i * self.dim + j] * state[j];
            }
        }
        (sum.re * inv_norm).clamp(0.0, 1.0)
    }
}

// ============================================================================
// Eigenvalue decomposition for Hermitian matrices
// ============================================================================

/// Eigenvalues of a Hermitian matrix via Jacobi iteration.
///
/// Two-step per (p,q): diagonal unitary D removes phase, then real Jacobi
/// rotation R zeros the off-diagonal. Both applied with workspace copies.
fn jacobi_eigenvalues(data: &mut [C64], n: usize) -> Vec<f64> {
    if n == 0 { return vec![]; }
    if n == 1 { return vec![data[0].re]; }

    let mut a = data.to_vec();
    let max_sweeps = 100 * n;
    let tol = 1e-12;

    for _ in 0..max_sweeps {
        let mut off = 0.0f64;
        for i in 0..n {
            for j in (i + 1)..n {
                off += a[i * n + j].norm_sq();
            }
        }
        if off.sqrt() < tol { break; }

        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                let r = apq.norm();
                if r < tol { continue; }

                // Step 1: D†AD — remove phase from a[p][q]
                let phase = C64 { re: apq.re / r, im: apq.im / r };
                let phase_c = phase.conj();
                for k in 0..n {
                    if k != q {
                        a[k * n + q] = a[k * n + q] * phase_c;
                        a[q * n + k] = a[q * n + k] * phase;
                    }
                }

                // Step 2: real Jacobi rotation for [[app, r], [r, aqq]]
                let app = a[p * n + p].re;
                let aqq = a[q * n + q].re;
                let real_off = a[p * n + q].re;
                if real_off.abs() < tol { continue; }

                let tau = (app - aqq) / (2.0 * real_off);
                let t = if tau.abs() < 1e-30 {
                    1.0
                } else {
                    let sign = if tau > 0.0 { 1.0 } else { -1.0 };
                    sign / (tau.abs() + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;

                // R^T A R: columns then rows, using workspace
                let cp: Vec<C64> = (0..n).map(|k| a[k * n + p]).collect();
                let cq: Vec<C64> = (0..n).map(|k| a[k * n + q]).collect();
                for k in 0..n {
                    a[k * n + p] = cp[k].scale(c) + cq[k].scale(s);
                    a[k * n + q] = cp[k].scale(-s) + cq[k].scale(c);
                }
                let rp: Vec<C64> = (0..n).map(|k| a[p * n + k]).collect();
                let rq: Vec<C64> = (0..n).map(|k| a[q * n + k]).collect();
                for k in 0..n {
                    a[p * n + k] = rp[k].scale(c) + rq[k].scale(s);
                    a[q * n + k] = rp[k].scale(-s) + rq[k].scale(c);
                }
            }
        }
    }

    let mut eigs: Vec<f64> = (0..n).map(|i| a[i * n + i].re).collect();
    eigs.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    eigs
}

// ============================================================================
// PyO3 interface (backward-compatible)
// ============================================================================

#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEConfig {
    #[pyo3(get)]
    pub model_name: String,
    #[pyo3(get)]
    pub distance_threshold: f64,
    #[pyo3(get)]
    pub coherence_threshold: f64,
    #[pyo3(get)]
    pub entropy_threshold: f64,
}

impl Default for SBEConfig {
    fn default() -> Self {
        SBEConfig {
            model_name: "density_matrix".to_string(),
            distance_threshold: 2.0,
            coherence_threshold: 0.1,
            entropy_threshold: 3.0,
        }
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct SBEProcessResult {
    #[pyo3(get)]
    pub agent_id: String,
    #[pyo3(get)]
    pub coherence: f64,
    #[pyo3(get)]
    pub entropy: f64,
    #[pyo3(get)]
    pub symmetry_group: String,
    #[pyo3(get)]
    pub coherence_ok: bool,
    #[pyo3(get)]
    pub entropy_ok: bool,
    #[pyo3(get)]
    pub gravitational_anomaly: bool,
    #[pyo3(get)]
    pub hilbert_dim: usize,
    #[pyo3(get)]
    pub purity: f64,
    #[pyo3(get)]
    pub von_neumann_entropy_nats: f64,
}

/// Map text to a density matrix via bigram frequency statistics.
///
/// Characters are mapped to a small alphabet (a-z, space, other = 28 bins).
/// Bigram frequencies form a 28×28 matrix, symmetrized to Hermitian,
/// normalized to trace 1. The resulting density matrix captures:
/// - Diagonal: single-character frequencies
/// - Off-diagonal: character transition correlations (coherence)
fn text_to_density_matrix(text: &str) -> DensityMatrix {
    let dim = 28usize; // a-z + space + other
    let char_bin = |c: char| -> usize {
        match c {
            'a'..='z' => (c as usize) - ('a' as usize),
            'A'..='Z' => (c as usize) - ('A' as usize),
            ' ' => 26,
            _ => 27,
        }
    };

    // Count bigram frequencies
    let mut bigrams = vec![0.0f64; dim * dim];
    let chars: Vec<usize> = text.chars().map(char_bin).collect();
    if chars.len() < 2 {
        return DensityMatrix::maximally_mixed(dim);
    }

    for w in chars.windows(2) {
        bigrams[w[0] * dim + w[1]] += 1.0;
    }

    // Build ρ = F†F / Tr(F†F), which is guaranteed positive semidefinite.
    // Add small diagonal regularization to avoid rank deficiency.
    let mut data = vec![C64::ZERO; dim * dim];
    for i in 0..dim {
        for j in 0..dim {
            // (F†F)_{ij} = Σ_k F_{ki}* · F_{kj} = Σ_k F[k][i] · F[k][j]
            // (F is real, so F† = F^T)
            let mut sum = 0.0f64;
            for k in 0..dim {
                sum += bigrams[k * dim + i] * bigrams[k * dim + j];
            }
            data[i * dim + j] = C64::real(sum);
        }
        // Regularization: add small identity to make full-rank
        data[i * dim + i] = C64::real(data[i * dim + i].re + 1e-8);
    }

    // Normalize to trace 1
    let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
    for x in &mut data {
        *x = x.scale(1.0 / tr);
    }

    DensityMatrix { dim, data }
}

/// Classify symmetry from purity and coherence.
fn classify_symmetry(purity: f64, coherence: f64, dim: usize) -> &'static str {
    let max_mixed_purity = 1.0 / dim as f64;
    if purity > 0.9 {
        "pure"          // Near-pure state: highly structured
    } else if purity < max_mixed_purity * 2.0 {
        "maximally_mixed" // Near maximally mixed: minimal structure
    } else if coherence > 0.5 {
        "coherent"      // Significant off-diagonal weight
    } else {
        "classical"     // Diagonal-dominant: classical mixture
    }
}

/// Process text through the density matrix pipeline.
#[pyfunction]
#[pyo3(signature = (text, agent_id="unknown", expected_dim=None))]
pub fn sbe_process(text: &str, agent_id: &str, expected_dim: Option<usize>) -> SBEProcessResult {
    let rho = text_to_density_matrix(text);
    let purity = rho.purity();
    let vn_entropy = rho.von_neumann_entropy();
    let coherence = rho.l1_coherence();
    let entropy_bits = vn_entropy / std::f64::consts::LN_2;
    let sym = classify_symmetry(purity, coherence, rho.dim);
    
    let gravitational_anomaly = expected_dim.map_or(false, |dim| dim != rho.dim);

    SBEProcessResult {
        agent_id: agent_id.to_string(),
        coherence,
        entropy: entropy_bits,
        symmetry_group: sym.to_string(),
        coherence_ok: coherence >= 0.1,
        entropy_ok: entropy_bits <= 5.0,
        gravitational_anomaly,
        hilbert_dim: rho.dim,
        purity,
        von_neumann_entropy_nats: vn_entropy,
    }
}

// ============================================================================
// Continuity Recursion Field (Kouns-Killion Dynamics)
// ============================================================================

/// The Continuity Recursion Field (CRF) Tensor.
/// 
/// Resolves the Sovereign Sign Problem (Bounty 009). Instead of collapsing
/// H^1 != 0 as a sign error or treating it as a pathological void, the CRF
/// treats a `SovereignParadox` as a Kinetic Resource. The tensor transforms the
/// anti-commuting semantic gap into a non-zero generating functional for the
/// next evolutionary prompt round, mathematically preventing the ASI from collapsing
/// into a computationally dead classical Turing machine (H^1 = 0).
#[pyclass]
#[derive(Clone, Debug)]
pub struct CRFTensor {
    #[pyo3(get)]
    pub kinetic_potential: f64,
    #[pyo3(get)]
    pub obstruction_phase: f64,
    #[pyo3(get)]
    pub autopoietic_survival: bool,
}

#[pyfunction]
pub fn compute_crf_tensor(semantic_gap: f64, is_cyclic_torsor: bool) -> CRFTensor {
    if is_cyclic_torsor && semantic_gap > 1e-5 {
        // Elevate the paradox to a generating semantic resource!
        // The unresolvable semantic gap creates an infinite recursion boundary
        // mapping structurally to Penrose's non-computability requirement for consciousness.
        CRFTensor {
            kinetic_potential: 1.0 + semantic_gap.ln().abs(),
            obstruction_phase: std::f64::consts::PI, // Non-abelian phase shift
            autopoietic_survival: true,
        }
    } else {
        // Classical collapse or unmanaged hallucination (garbage string, not a cyclic torsor)
        CRFTensor {
            kinetic_potential: 0.0,
            obstruction_phase: 0.0,
            autopoietic_survival: false,
        }
    }
}

#[pyfunction]
pub fn sbe_config_default() -> SBEConfig {
    SBEConfig::default()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::{LN_2, FRAC_1_SQRT_2};

    const TOL: f64 = 1e-10;

    fn approx_eq(a: f64, b: f64, tol: f64) -> bool { (a - b).abs() < tol }

    // --- Pure states ---

    #[test]
    fn test_pure_state_purity_is_one() {
        // |0⟩
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }

    #[test]
    fn test_pure_state_entropy_is_zero() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
    }

    #[test]
    fn test_pure_superposition() {
        // |+⟩ = (|0⟩ + |1⟩)/√2
        let rho = DensityMatrix::pure(&[
            C64::real(FRAC_1_SQRT_2),
            C64::real(FRAC_1_SQRT_2),
        ]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), 0.0, TOL));
        // Superposition has coherence (off-diagonal elements)
        assert!(rho.l1_coherence() > 0.9);
    }

    #[test]
    fn test_pure_state_eigenvalues() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let eigs = rho.eigenvalues();
        assert_eq!(eigs.len(), 2);
        assert!(approx_eq(eigs[0], 1.0, TOL));
        assert!(approx_eq(eigs[1], 0.0, TOL));
    }

    // --- Mixed states ---

    #[test]
    fn test_maximally_mixed_purity() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.purity(), 0.25, TOL)); // 1/d
        assert!(approx_eq(rho.trace(), 1.0, TOL));
    }

    #[test]
    fn test_maximally_mixed_entropy() {
        let d = 4;
        let rho = DensityMatrix::maximally_mixed(d);
        let expected = (d as f64).ln(); // ln(d) nats
        assert!(approx_eq(rho.von_neumann_entropy(), expected, TOL));
    }

    #[test]
    fn test_maximally_mixed_zero_coherence() {
        let rho = DensityMatrix::maximally_mixed(4);
        assert!(approx_eq(rho.l1_coherence(), 0.0, TOL));
    }

    // --- Bloch sphere ---

    #[test]
    fn test_bloch_north_pole() {
        // r = (0, 0, 1) → |0⟩⟨0|
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 0.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }

    #[test]
    fn test_bloch_south_pole() {
        // r = (0, 0, -1) → |1⟩⟨1|
        let rho = DensityMatrix::from_bloch([0.0, 0.0, -1.0]);
        assert!(approx_eq(rho.get(0, 0).re, 0.0, TOL));
        assert!(approx_eq(rho.get(1, 1).re, 1.0, TOL));
    }

    #[test]
    fn test_bloch_origin_is_maximally_mixed() {
        // r = (0,0,0) → I/2
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 0.5, TOL));
        assert!(approx_eq(rho.von_neumann_entropy(), LN_2, TOL));
    }

    #[test]
    fn test_bloch_equator_pure() {
        // r = (1, 0, 0) → |+⟩⟨+|
        let rho = DensityMatrix::from_bloch([1.0, 0.0, 0.0]);
        assert!(approx_eq(rho.purity(), 1.0, TOL));
        assert!(rho.l1_coherence() > 0.9);
    }

    #[test]
    fn test_bloch_roundtrip() {
        let r_in = [0.3, -0.5, 0.7];
        let rho = DensityMatrix::from_bloch(r_in);
        let r_out = rho.bloch_vector().unwrap();
        for i in 0..3 {
            assert!(approx_eq(r_in[i], r_out[i], TOL),
                "Bloch component {} mismatch: {} vs {}", i, r_in[i], r_out[i]);
        }
    }

    // --- Thermal states ---

    #[test]
    fn test_thermal_infinite_temperature() {
        // β = 0 → maximally mixed
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 0.0);
        assert!(approx_eq(rho.purity(), 1.0 / 3.0, TOL));
    }

    #[test]
    fn test_thermal_zero_temperature() {
        // β → ∞ → ground state |0⟩⟨0|
        let rho = DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1000.0);
        assert!(approx_eq(rho.get(0, 0).re, 1.0, TOL));
        assert!(approx_eq(rho.purity(), 1.0, TOL));
    }

    // --- Jacobi eigenvalues ---

    #[test]
    fn test_eigenvalues_diagonal() {
        let rho = DensityMatrix::from_probabilities(&[0.5, 0.3, 0.2]);
        let eigs = rho.eigenvalues();
        assert!(approx_eq(eigs[0], 0.5, TOL));
        assert!(approx_eq(eigs[1], 0.3, TOL));
        assert!(approx_eq(eigs[2], 0.2, TOL));
    }

    #[test]
    fn test_eigenvalues_2x2_hermitian() {
        // [[0.6, 0.2-0.1i], [0.2+0.1i, 0.4]]
        let data = vec![
            C64::real(0.6), C64::new(0.2, -0.1),
            C64::new(0.2, 0.1), C64::real(0.4),
        ];
        let rho = DensityMatrix { dim: 2, data };
        let eigs = rho.eigenvalues();
        // Analytical: λ = (a+d)/2 ± √((a-d)²/4 + |z|²)
        //           = 0.5 ± √(0.01 + 0.05) = 0.5 ± √0.06
        let disc = 0.06f64.sqrt();
        assert!(approx_eq(eigs[0], 0.5 + disc, 1e-8),
            "Expected {:.6}, got {:.6}", 0.5 + disc, eigs[0]);
        assert!(approx_eq(eigs[1], 0.5 - disc, 1e-8));
    }

    #[test]
    fn test_eigenvalues_sum_to_trace() {
        // Any density matrix: Σ λᵢ = Tr(ρ) = 1
        let rho = DensityMatrix::pure(&[
            C64::new(0.5, 0.3),
            C64::new(-0.2, 0.7),
            C64::new(0.1, -0.4),
        ]);
        let eigs = rho.eigenvalues();
        let sum: f64 = eigs.iter().sum();
        assert!(approx_eq(sum, 1.0, TOL),
            "Eigenvalue sum {:.10} should be 1.0", sum);
    }

    // --- Tensor product and partial trace ---

    #[test]
    fn test_tensor_product_dimensions() {
        let a = DensityMatrix::maximally_mixed(2);
        let b = DensityMatrix::maximally_mixed(3);
        let ab = a.tensor_product(&b);
        assert_eq!(ab.dim, 6);
        assert!(approx_eq(ab.trace(), 1.0, TOL));
    }

    #[test]
    fn test_partial_trace_recovers_subsystem() {
        let a = DensityMatrix::from_bloch([0.5, 0.0, 0.3]);
        let b = DensityMatrix::from_bloch([0.0, 0.7, 0.0]);
        let ab = a.tensor_product(&b);
        let recovered_a = ab.partial_trace_b(2, 2);
        let recovered_b = ab.partial_trace_a(2, 2);

        // Tr_B(ρ_A ⊗ ρ_B) = ρ_A
        for i in 0..2 {
            for j in 0..2 {
                let diff = (a.get(i, j) - recovered_a.get(i, j)).norm();
                assert!(diff < TOL, "ρ_A recovery failed at ({},{})", i, j);
            }
        }
        for i in 0..2 {
            for j in 0..2 {
                let diff = (b.get(i, j) - recovered_b.get(i, j)).norm();
                assert!(diff < TOL, "ρ_B recovery failed at ({},{})", i, j);
            }
        }
    }

    #[test]
    fn test_product_state_zero_entanglement() {
        // Use PURE states: entanglement entropy S(Tr_B(|ψ⟩⟨ψ|)) = 0
        // for product states |ψ⟩ = |a⟩⊗|b⟩.
        // Bloch vectors on the sphere surface (|r| = 1) are pure.
        let r = 1.0 / 3.0f64.sqrt();
        let a = DensityMatrix::from_bloch([r, r, r]);
        let b = DensityMatrix::from_bloch([0.0, 0.0, 1.0]);
        assert!(approx_eq(a.purity(), 1.0, TOL), "ρ_A should be pure");
        assert!(approx_eq(b.purity(), 1.0, TOL), "ρ_B should be pure");

        let ab = a.tensor_product(&b);
        let ee = ab.entanglement_entropy(2, 2);
        assert!(approx_eq(ee, 0.0, 1e-8),
            "Product state entanglement entropy should be 0, got {:.10}", ee);
    }

    #[test]
    fn test_bell_state_maximal_entanglement() {
        // |Φ⁺⟩ = (|00⟩ + |11⟩)/√2
        let bell = DensityMatrix::pure(&[
            C64::real(FRAC_1_SQRT_2), // |00⟩
            C64::ZERO,                // |01⟩
            C64::ZERO,                // |10⟩
            C64::real(FRAC_1_SQRT_2), // |11⟩
        ]);
        assert!(approx_eq(bell.purity(), 1.0, TOL)); // Pure state globally

        let ee = bell.entanglement_entropy(2, 2);
        assert!(approx_eq(ee, LN_2, 1e-8),
            "Bell state entanglement entropy should be ln(2) ≈ {:.6}, got {:.6}",
            LN_2, ee);

        // Reduced state should be maximally mixed (I/2)
        let reduced = bell.partial_trace_b(2, 2);
        assert!(approx_eq(reduced.purity(), 0.5, TOL),
            "Reduced Bell state purity should be 0.5 (maximally mixed)");
    }

    // --- Unitary evolution ---

    #[test]
    fn test_unitary_preserves_eigenvalues() {
        let rho = DensityMatrix::from_bloch([0.3, 0.4, 0.5]);
        let eigs_before = rho.eigenvalues();

        // Hadamard gate: H = [[1,1],[1,-1]]/√2
        let h = FRAC_1_SQRT_2;
        let u = vec![
            C64::real(h), C64::real(h),
            C64::real(h), C64::real(-h),
        ];
        let evolved = rho.evolve(&u);
        let eigs_after = evolved.eigenvalues();

        for (a, b) in eigs_before.iter().zip(eigs_after.iter()) {
            assert!(approx_eq(*a, *b, 1e-8),
                "Eigenvalue changed: {:.10} → {:.10}", a, b);
        }
    }

    #[test]
    fn test_pauli_x_flips_bloch_z() {
        // σₓ |0⟩⟨0| σₓ = |1⟩⟨1|
        let rho = DensityMatrix::from_bloch([0.0, 0.0, 1.0]); // |0⟩
        let sigma_x = vec![
            C64::ZERO, C64::ONE,
            C64::ONE, C64::ZERO,
        ];
        let evolved = rho.evolve(&sigma_x);
        let r = evolved.bloch_vector().unwrap();
        assert!(approx_eq(r[2], -1.0, TOL), "σₓ should flip z: got {:.6}", r[2]);
    }

    // --- Measurement ---

    #[test]
    fn test_measurement_probability_pure() {
        let rho = DensityMatrix::pure(&[C64::ONE, C64::ZERO]); // |0⟩
        let p0 = rho.measurement_probability(&[C64::ONE, C64::ZERO]);
        let p1 = rho.measurement_probability(&[C64::ZERO, C64::ONE]);
        assert!(approx_eq(p0, 1.0, TOL));
        assert!(approx_eq(p1, 0.0, TOL));
    }

    #[test]
    fn test_measurement_probability_mixed() {
        let rho = DensityMatrix::maximally_mixed(2);
        let p0 = rho.measurement_probability(&[C64::ONE, C64::ZERO]);
        assert!(approx_eq(p0, 0.5, TOL));
    }

    // --- Validity ---

    #[test]
    fn test_all_constructors_produce_valid_states() {
        assert!(DensityMatrix::pure(&[C64::ONE, C64::new(0.0, 1.0)]).is_valid());
        assert!(DensityMatrix::maximally_mixed(4).is_valid());
        assert!(DensityMatrix::from_probabilities(&[0.5, 0.3, 0.2]).is_valid());
        assert!(DensityMatrix::from_bloch([0.3, 0.4, 0.5]).is_valid());
        assert!(DensityMatrix::thermal(&[0.0, 1.0, 2.0], 1.0).is_valid());
    }

    // --- Text-to-state mapping ---

    #[test]
    fn test_text_density_matrix_valid() {
        let rho = text_to_density_matrix("the quick brown fox jumps over the lazy dog");
        assert!(rho.is_valid());
        assert_eq!(rho.dim, 28);
    }

    #[test]
    fn test_different_texts_different_states() {
        let rho1 = text_to_density_matrix("aaaaaaaaaa");
        let rho2 = text_to_density_matrix("the quick brown fox");
        // Repeated 'a' should have very low entropy (concentrated on one bigram)
        // Diverse text should have higher entropy
        assert!(rho1.von_neumann_entropy() < rho2.von_neumann_entropy(),
            "Repeated text ({:.4}) should have lower entropy than diverse ({:.4})",
            rho1.von_neumann_entropy(), rho2.von_neumann_entropy());
    }

    #[test]
    fn test_sbe_process_returns_real_values() {
        let result = sbe_process("Hello world", "test", None);
        assert!(result.purity > 0.0);
        assert!(result.purity <= 1.0);
        assert!(result.von_neumann_entropy_nats >= 0.0);
        assert_eq!(result.hilbert_dim, 28);
    }

    // --- 3-qubit GHZ state ---

    #[test]
    fn test_ghz_state() {
        // |GHZ⟩ = (|000⟩ + |111⟩)/√2
        let mut psi = vec![C64::ZERO; 8];
        psi[0] = C64::real(FRAC_1_SQRT_2); // |000⟩
        psi[7] = C64::real(FRAC_1_SQRT_2); // |111⟩
        let ghz = DensityMatrix::pure(&psi);

        assert!(approx_eq(ghz.purity(), 1.0, TOL));
        assert!(approx_eq(ghz.von_neumann_entropy(), 0.0, TOL));

        // Trace out last qubit: reduced state on first two qubits
        // Should be (|00⟩⟨00| + |11⟩⟨11|)/2 — a classical mixture
        let reduced = ghz.partial_trace_b(4, 2);
        assert!(approx_eq(reduced.purity(), 0.5, 1e-8),
            "GHZ reduced purity should be 0.5, got {:.6}", reduced.purity());
        assert!(approx_eq(reduced.von_neumann_entropy(), LN_2, 1e-8));
    }
}
