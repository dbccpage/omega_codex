//! --- yaml
//! title: magic_gap
//! file_name: magic_gap.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/magic_gap.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Magic Gap Engine (ANA000000003-E: Negative Magic Gap Strategy)
//
// Implements the "Stabilizer Entropy of Subspaces" framework
// (Cepollaro et al., arXiv:2512.23013).
//
// The Fermion Sign Problem maps to high Stabilizer Entropy (Magic).
// A *negative* magic gap means embedding a system into a larger Hilbert
// space makes it *easier* to simulate — the "magic" cost decreases.
//
// Mathematical core:
//   M(ψ) = 1 - (1/d^n) Σ_a |⟨ψ|D_a|ψ⟩|⁴   (Stabilizer Entropy)
//   ΔM(E) = M_extrinsic - M_intrinsic        (Magic Gap)
//   ΔM < 0 ⟹ embedding reduces simulation cost
//
// Implements:
//   - n-qubit SE via Pauli expectation values
//   - d-dimensional qudit SE via Weyl-Heisenberg operators
//   - [[4,2,2]] stabilizer code (paradigmatic negative-gap embedding)
//   - Analytical average SE formulas (Theorem 1 from paper)
//   - Monte Carlo average SE estimation with Haar-random states
//   - Magic gap diagnostic engine

use pyo3::prelude::*;
use rayon::prelude::*;
use std::f64::consts::PI;
use wide::f64x4;

// ============================================================================
// C64 Complex Arithmetic
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub(crate) struct C64 { pub(crate) re: f64, pub(crate) im: f64 }

impl C64 {
    pub(crate) const ZERO: C64 = C64 { re: 0.0, im: 0.0 };

    fn new(re: f64, im: f64) -> Self { C64 { re, im } }
    fn conj(self) -> Self { C64 { re: self.re, im: -self.im } }
    fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }

    fn from_polar(r: f64, theta: f64) -> Self {
        C64 { re: r * theta.cos(), im: r * theta.sin() }
    }
}

impl std::ops::Add for C64 {
    type Output = C64;
    fn add(self, rhs: C64) -> C64 {
        C64 { re: self.re + rhs.re, im: self.im + rhs.im }
    }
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

impl std::ops::Mul<f64> for C64 {
    type Output = C64;
    fn mul(self, rhs: f64) -> C64 {
        C64 { re: self.re * rhs, im: self.im * rhs }
    }
}

/// ω^n where ω = e^{2πi/d}
fn omega_pow(d: usize, n: usize) -> C64 {
    C64::from_polar(1.0, 2.0 * PI * (n % d) as f64 / d as f64)
}

// ============================================================================
// n-Qubit Stabilizer Entropy (Pauli group = WH group for d=2)
// ============================================================================

/// ⟨ψ|X^x Z^z|ψ⟩ for an n-qubit state.
///
/// x, z are bitmasks encoding which qubits carry X resp. Z.
/// Action: X^x Z^z |k⟩ = (−1)^{popcount(k ∧ z)} |k ⊕ x⟩
///
/// Uses 4-way unrolled accumulation to improve instruction-level parallelism.
pub(crate) fn pauli_expectation(state: &[C64], x: usize, z: usize) -> C64 {
    let dim = state.len();
    let mut acc0 = C64::ZERO;
    let mut acc1 = C64::ZERO;
    let mut acc2 = C64::ZERO;
    let mut acc3 = C64::ZERO;
    let dim4 = dim / 4 * 4;
    for k in (0..dim4).step_by(4) {
        let sign0 = if (k & z).count_ones() % 2 == 0 { 1.0 } else { -1.0 };
        let sign1 = if ((k + 1) & z).count_ones() % 2 == 0 { 1.0 } else { -1.0 };
        let sign2 = if ((k + 2) & z).count_ones() % 2 == 0 { 1.0 } else { -1.0 };
        let sign3 = if ((k + 3) & z).count_ones() % 2 == 0 { 1.0 } else { -1.0 };
        acc0 = acc0 + state[k].conj() * state[k ^ x] * sign0;
        acc1 = acc1 + state[k + 1].conj() * state[(k + 1) ^ x] * sign1;
        acc2 = acc2 + state[k + 2].conj() * state[(k + 2) ^ x] * sign2;
        acc3 = acc3 + state[k + 3].conj() * state[(k + 3) ^ x] * sign3;
    }
    let mut result = acc0 + acc1 + acc2 + acc3;
    for k in dim4..dim {
        let sign = if (k & z).count_ones() % 2 == 0 { 1.0 } else { -1.0 };
        result = result + state[k].conj() * state[k ^ x] * sign;
    }
    result
}

/// Multiqubit stabilizer entropy: M(ψ) = 1 − (1/2^n) Σ_{P} |⟨ψ|P|ψ⟩|⁴
///
/// Sums over all 4^n Pauli operators (x, z) ∈ {0..2^n−1}².
/// Uses Rayon for outer-loop parallelism.
pub(crate) fn qubit_se(state: &[C64], n_qubits: usize) -> f64 {
    let dim = 1usize << n_qubits;
    assert_eq!(state.len(), dim);

    let sum_fourth: f64 = (0..dim * dim)
        .into_par_iter()
        .map(|k| {
            let x = k % dim;
            let z = k / dim;
            let exp = pauli_expectation(state, x, z);
            let ns = exp.norm_sq();
            ns * ns
        })
        .sum();

    1.0 - sum_fourth / (dim as f64)
}

// ============================================================================
// Single-Qudit Stabilizer Entropy (General dimension d)
// ============================================================================

/// ⟨ψ|X^{a₁} Z^{a₂}|ψ⟩ for a d-dimensional qudit.
///
/// X|k⟩ = |k+1 mod d⟩,  Z|k⟩ = ω^k |k⟩,  ω = e^{2πi/d}
fn qudit_wh_expectation(state: &[C64], d: usize, a1: usize, a2: usize) -> C64 {
    let mut result = C64::ZERO;
    for k in 0..d {
        let phase = omega_pow(d, (a2 * k) % d);
        let target = (k + a1) % d;
        result = result + state[k].conj() * phase * state[target];
    }
    result
}

/// Single-qudit SE: M(ψ) = 1 − (1/d) Σ_{a₁,a₂} |⟨ψ|X^{a₁}Z^{a₂}|ψ⟩|⁴
///
/// Uses f64x4 to batch-accumulate four |⟨ψ|D_a|ψ⟩|⁴ terms at a time.
pub(crate) fn qudit_se(state: &[C64], d: usize) -> f64 {
    assert_eq!(state.len(), d);

    let mut sum_fourth = 0.0f64;
    let mut buf = [0.0f64; 4];
    let mut buf_len = 0usize;
    for a1 in 0..d {
        for a2 in 0..d {
            let exp = qudit_wh_expectation(state, d, a1, a2);
            let ns = exp.norm_sq();
            buf[buf_len] = ns * ns;
            buf_len += 1;
            if buf_len == 4 {
                sum_fourth += f64x4::from(buf).reduce_add();
                buf_len = 0;
            }
        }
    }
    for i in 0..buf_len {
        sum_fourth += buf[i];
    }
    1.0 - sum_fourth / (d as f64)
}

// ============================================================================
// [[4,2,2]] Stabilizer Code
// ============================================================================

/// Embed a 4-dimensional state into 16 dimensions via the [[4,2,2]] code.
///
/// Codewords (stabilizer generators XXXX, ZZZZ):
///   |00_L⟩ = (|0000⟩ + |1111⟩)/√2
///   |01_L⟩ = (|0011⟩ + |1100⟩)/√2
///   |10_L⟩ = (|0101⟩ + |1010⟩)/√2
///   |11_L⟩ = (|0110⟩ + |1001⟩)/√2
pub(crate) fn embed_422(state: &[C64]) -> Vec<C64> {
    assert_eq!(state.len(), 4);
    let s = 1.0 / 2.0_f64.sqrt();
    let mut big = vec![C64::ZERO; 16];

    big[0b0000] = big[0b0000] + state[0] * s;
    big[0b1111] = big[0b1111] + state[0] * s;

    big[0b0011] = big[0b0011] + state[1] * s;
    big[0b1100] = big[0b1100] + state[1] * s;

    big[0b0101] = big[0b0101] + state[2] * s;
    big[0b1010] = big[0b1010] + state[2] * s;

    big[0b0110] = big[0b0110] + state[3] * s;
    big[0b1001] = big[0b1001] + state[3] * s;

    big
}

// ============================================================================
// Analytical Average SE (Theorem from arXiv:2512.23013)
// ============================================================================

/// Average multiqubit SE for d_S = 2^m.
///   E[M] = 1 − 4/(d_S + 3)
fn avg_se_multiqubit(d_s: usize) -> f64 {
    1.0 - 4.0 / (d_s as f64 + 3.0)
}

/// Average single-qudit SE for dimension d.
///   d odd:  E[M] = 1 − 3/(d + 2)
///   d even: E[M] = 1 − 3(d + 2)/((d + 1)(d + 3))
fn avg_se_qudit(d: usize) -> f64 {
    let df = d as f64;
    if d % 2 == 1 {
        1.0 - 3.0 / (df + 2.0)
    } else {
        1.0 - 3.0 * (df + 2.0) / ((df + 1.0) * (df + 3.0))
    }
}

// ============================================================================
// Random State Generation (Haar measure)
// ============================================================================

/// Haar-random pure state in C^d via complex Gaussian + normalize.
pub(crate) fn haar_random_state(d: usize) -> Vec<C64> {
    let mut state = Vec::with_capacity(d);
    let mut norm_sq = 0.0f64;

    for _ in 0..d {
        let u1: f64 = rand::random::<f64>().max(1e-30);
        let u2: f64 = rand::random::<f64>();
        let r = (-2.0_f64 * u1.ln()).sqrt();
        let z = C64::new(r * (2.0 * PI * u2).cos(), r * (2.0 * PI * u2).sin());
        norm_sq += z.norm_sq();
        state.push(z);
    }

    let inv_norm = 1.0 / norm_sq.sqrt();
    for z in &mut state {
        *z = C64::new(z.re * inv_norm, z.im * inv_norm);
    }
    state
}

/// Monte Carlo average SE for n-qubit states.
fn mc_avg_se_qubit(n_qubits: usize, n_samples: usize) -> f64 {
    let dim = 1usize << n_qubits;
    let mut sum = 0.0f64;
    for _ in 0..n_samples {
        let state = haar_random_state(dim);
        sum += qubit_se(&state, n_qubits);
    }
    sum / n_samples as f64
}

/// Monte Carlo average magic gap for [[4,2,2]] code.
///
/// gap_type: "qubit" (2-qubit intrinsic) or "qudit" (4-dim qudit intrinsic)
fn mc_magic_gap_422(n_samples: usize, gap_type: &str) -> (f64, f64) {
    let mut sum = 0.0f64;
    let mut sum_sq = 0.0f64;

    for _ in 0..n_samples {
        let small = haar_random_state(4);
        let big = embed_422(&small);
        let ext = qubit_se(&big, 4);
        let int = match gap_type {
            "qubit" => qubit_se(&small, 2),
            _ => qudit_se(&small, 4),
        };
        let gap = ext - int;
        sum += gap;
        sum_sq += gap * gap;
    }

    let mean = sum / n_samples as f64;
    let var = (sum_sq / n_samples as f64 - mean * mean).max(0.0);
    (mean, var.sqrt())
}

// ============================================================================
// PyO3 Interface
// ============================================================================

/// Full diagnostic from a magic gap calculation.
#[pyclass]
#[derive(Clone, Debug)]
pub struct MagicGapResult {
    #[pyo3(get)]
    pub intrinsic_se: f64,
    #[pyo3(get)]
    pub extrinsic_se: f64,
    #[pyo3(get)]
    pub magic_gap: f64,
    #[pyo3(get)]
    pub is_negative_gap: bool,
    #[pyo3(get)]
    pub intrinsic_type: String,
}

#[pymethods]
impl MagicGapResult {
    #[new]
    fn new(
        intrinsic_se: f64,
        extrinsic_se: f64,
        magic_gap: f64,
        is_negative_gap: bool,
        intrinsic_type: String,
    ) -> Self {
        MagicGapResult { intrinsic_se, extrinsic_se, magic_gap, is_negative_gap, intrinsic_type }
    }
}

/// Multiqubit stabilizer entropy for an n-qubit state.
///
/// amplitudes: [(re, im), ...] for each computational basis amplitude.
#[pyfunction]
pub fn compute_qubit_se(amplitudes: Vec<(f64, f64)>, n_qubits: usize) -> f64 {
    let state: Vec<C64> = amplitudes.iter().map(|&(r, i)| C64::new(r, i)).collect();
    qubit_se(&state, n_qubits)
}

/// Single-qudit stabilizer entropy.
#[pyfunction]
pub fn compute_qudit_se(amplitudes: Vec<(f64, f64)>, d: usize) -> f64 {
    let state: Vec<C64> = amplitudes.iter().map(|&(r, i)| C64::new(r, i)).collect();
    qudit_se(&state, d)
}

/// Embed via [[4,2,2]] and compute magic gap.
///
/// intrinsic_type: "qudit" (4-dim, yields negative gap) or "qubit" (2-qubit, zero gap).
#[pyfunction]
#[pyo3(signature = (amplitudes, intrinsic_type="qudit"))]
pub fn compute_magic_gap_422(amplitudes: Vec<(f64, f64)>, intrinsic_type: &str) -> MagicGapResult {
    let state: Vec<C64> = amplitudes.iter().map(|&(r, i)| C64::new(r, i)).collect();
    assert_eq!(state.len(), 4);

    let big = embed_422(&state);
    let ext = qubit_se(&big, 4);
    let int = match intrinsic_type {
        "qubit" => qubit_se(&state, 2),
        _ => qudit_se(&state, 4),
    };
    let gap = ext - int;

    MagicGapResult {
        intrinsic_se: int,
        extrinsic_se: ext,
        magic_gap: gap,
        is_negative_gap: gap < -1e-10,
        intrinsic_type: intrinsic_type.to_string(),
    }
}

/// Monte Carlo estimation of average magic gap for [[4,2,2]].
///
/// Returns (mean_gap, std_gap).
#[pyfunction]
#[pyo3(signature = (n_samples=1000, intrinsic_type="qudit"))]
pub fn mc_magic_gap(n_samples: usize, intrinsic_type: &str) -> (f64, f64) {
    mc_magic_gap_422(n_samples, intrinsic_type)
}

/// Analytical average SE from closed-form Haar integral.
///
/// system_type: "qubit" (d_S = 2^m multiqubit) or "qudit" (general d).
#[pyfunction]
pub fn analytical_avg_se(d_s: usize, system_type: &str) -> f64 {
    match system_type {
        "qubit" => avg_se_multiqubit(d_s),
        _ => avg_se_qudit(d_s),
    }
}

// ============================================================================
// Jordan-Wigner Half-Filling Embedding
// ============================================================================

/// States at half-filling: basis states with exactly n/2 bits set.
///
/// For n fermions at half filling, the physical subspace has dimension
/// C(n, n/2) embedded in the 2^n qubit Hilbert space.
fn half_filling_basis(n_qubits: usize) -> Vec<usize> {
    let target = n_qubits / 2;
    let dim = 1usize << n_qubits;
    (0..dim)
        .filter(|k| k.count_ones() as usize == target)
        .collect()
}

/// Embed a half-filling state into the full qubit space.
///
/// `coeffs`: amplitudes in the half-filling subspace (length = C(n, n/2))
/// Returns: amplitudes in the full 2^n qubit space.
pub(crate) fn embed_jw_half(coeffs: &[C64], n_qubits: usize) -> Vec<C64> {
    let basis = half_filling_basis(n_qubits);
    assert_eq!(coeffs.len(), basis.len());

    let dim = 1usize << n_qubits;
    let mut big = vec![C64::ZERO; dim];
    for (i, &k) in basis.iter().enumerate() {
        big[k] = coeffs[i];
    }
    big
}

/// Monte Carlo magic gap for Jordan-Wigner half-filling embedding.
///
/// Generates random states in the half-filling subspace and computes
/// the gap between extrinsic (n-qubit) and intrinsic SE.
fn mc_magic_gap_jw(n_qubits: usize, n_samples: usize) -> (f64, f64) {
    let basis = half_filling_basis(n_qubits);
    let d_small = basis.len();

    // Intrinsic SE needs the closest power-of-2 dimension
    let n_small_qubits = (d_small as f64).log2().ceil() as usize;

    let mut sum = 0.0f64;
    let mut sum_sq = 0.0f64;

    for _ in 0..n_samples {
        // Random state in subspace
        let coeffs = haar_random_state(d_small);

        // Extrinsic: embed in full qubit space
        let big = embed_jw_half(&coeffs, n_qubits);
        let ext = qubit_se(&big, n_qubits);

        // Intrinsic: treat as n_small_qubits system (pad if needed)
        let d_padded = 1usize << n_small_qubits;
        let int = if d_small == d_padded {
            qubit_se(&coeffs, n_small_qubits)
        } else {
            // Pad the state to power-of-2
            let mut padded = vec![C64::ZERO; d_padded];
            for i in 0..d_small {
                padded[i] = coeffs[i];
            }
            qubit_se(&padded, n_small_qubits)
        };

        let gap = ext - int;
        sum += gap;
        sum_sq += gap * gap;
    }

    let mean = sum / n_samples as f64;
    let var = (sum_sq / n_samples as f64 - mean * mean).max(0.0);
    (mean, var.sqrt())
}

// ============================================================================
// Z₂ Worldline Graph & Frustration Analysis
// ============================================================================

/// A worldline graph with Z₂ edge signs.
///
/// Edges carry signs: +1 (no exchange) or -1 (fermion exchange).
/// The frustration analysis finds fundamental cycles and checks holonomy.
struct Z2WorldlineGraph {
    num_vertices: usize,
    edges: Vec<(usize, usize)>,
    signs: Vec<i8>,              // +1 or -1 per edge
    adj: Vec<Vec<(usize, usize)>>, // adj[v] = [(neighbor, edge_idx), ...]
}

impl Z2WorldlineGraph {
    fn new(num_vertices: usize, edges: Vec<(usize, usize)>, signs: Vec<i8>) -> Self {
        assert_eq!(edges.len(), signs.len());
        let mut adj = vec![Vec::new(); num_vertices];
        for (idx, &(u, v)) in edges.iter().enumerate() {
            adj[u].push((v, idx));
            adj[v].push((u, idx));
        }
        Z2WorldlineGraph { num_vertices, edges, signs, adj }
    }

    /// Find a spanning forest via BFS and return (tree_edges_set, parent_map).
    fn spanning_tree(&self) -> (Vec<bool>, Vec<Option<(usize, usize)>>) {
        let ne = self.edges.len();
        let mut in_tree = vec![false; ne];
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; self.num_vertices];
        let mut visited = vec![false; self.num_vertices];

        for start in 0..self.num_vertices {
            if visited[start] { continue; }
            visited[start] = true;
            let mut queue = std::collections::VecDeque::new();
            queue.push_back(start);

            while let Some(v) = queue.pop_front() {
                for &(w, eidx) in &self.adj[v] {
                    if !visited[w] {
                        visited[w] = true;
                        in_tree[eidx] = true;
                        parent[w] = Some((v, eidx));
                        queue.push_back(w);
                    }
                }
            }
        }

        (in_tree, parent)
    }

    /// Find a path in the spanning tree from u to v using parent pointers.
    fn tree_path(
        &self,
        u: usize,
        v: usize,
        parent: &[Option<(usize, usize)>],
    ) -> Vec<usize> {
        // Find ancestors of u
        let mut ancestors_u = std::collections::HashMap::new();
        let mut curr = u;
        let mut depth = 0usize;
        loop {
            ancestors_u.insert(curr, depth);
            if let Some((p, _)) = parent[curr] {
                curr = p;
                depth += 1;
            } else {
                break;
            }
        }

        // Walk from v to find LCA
        let mut path_v_edges = Vec::new();
        curr = v;
        while !ancestors_u.contains_key(&curr) {
            if let Some((p, eidx)) = parent[curr] {
                path_v_edges.push(eidx);
                curr = p;
            } else {
                return vec![]; // different components
            }
        }
        let lca = curr;

        // Walk from u to LCA
        let mut path_u_edges = Vec::new();
        curr = u;
        while curr != lca {
            if let Some((p, eidx)) = parent[curr] {
                path_u_edges.push(eidx);
                curr = p;
            } else {
                break;
            }
        }

        path_v_edges.reverse();
        path_u_edges.extend(path_v_edges);
        path_u_edges
    }

    /// Compute frustration analysis: for each non-tree edge, find the
    /// fundamental cycle and compute its Z₂ holonomy.
    fn frustration_analysis(&self) -> FrustrationAnalysis {
        let (in_tree, parent) = self.spanning_tree();
        let mut n_frustrated = 0usize;
        let mut n_trivial = 0usize;
        let beta_1 = self.edges.len() as i64
            - self.num_vertices as i64
            + {
                // Count components
                let mut visited = vec![false; self.num_vertices];
                let mut c = 0i64;
                for s in 0..self.num_vertices {
                    if !visited[s] {
                        c += 1;
                        let mut q = std::collections::VecDeque::new();
                        q.push_back(s);
                        while let Some(v) = q.pop_front() {
                            if visited[v] { continue; }
                            visited[v] = true;
                            for &(w, _) in &self.adj[v] {
                                if !visited[w] { q.push_back(w); }
                            }
                        }
                    }
                }
                c
            };

        for (eidx, &(u, v)) in self.edges.iter().enumerate() {
            if in_tree[eidx] { continue; }

            // Fundamental cycle: tree path u→v plus edge (u,v)
            let path_edges = self.tree_path(u, v, &parent);

            // Holonomy = product of signs along the cycle
            let mut holonomy: i8 = self.signs[eidx]; // the non-tree edge
            for &pedge in &path_edges {
                holonomy *= self.signs[pedge];
            }

            if holonomy == -1 {
                n_frustrated += 1;
            } else {
                n_trivial += 1;
            }
        }

        let beta_1 = beta_1.max(0) as usize;
        let frac = if beta_1 > 0 { n_frustrated as f64 / beta_1 as f64 } else { 0.0 };
        let predicted_sign = if beta_1 > 0 {
            (1.0 - 2.0 * frac).powi(beta_1 as i32)
        } else {
            1.0
        };

        FrustrationAnalysis {
            beta_1,
            n_frustrated,
            n_trivial,
            frustration_fraction: frac,
            predicted_avg_sign: predicted_sign,
        }
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct FrustrationAnalysis {
    #[pyo3(get)]
    pub beta_1: usize,
    #[pyo3(get)]
    pub n_frustrated: usize,
    #[pyo3(get)]
    pub n_trivial: usize,
    #[pyo3(get)]
    pub frustration_fraction: f64,
    #[pyo3(get)]
    pub predicted_avg_sign: f64,
}

/// Build a fermion worldline graph and compute Z₂ frustration analysis.
///
/// l: spatial sites, t: time slices, p_hop: hopping probability,
/// triangular: if true, add next-nearest-neighbor hops (non-bipartite).
#[pyfunction]
#[pyo3(signature = (l, t, p_hop, triangular=false, seed=42))]
pub fn compute_frustration(l: usize, t: usize, p_hop: f64, triangular: bool, seed: u64)
    -> FrustrationAnalysis
{
    use std::collections::HashSet;

    let num_vertices = l * t;
    let mut edges = Vec::new();
    let mut signs = Vec::new();
    let mut seen = HashSet::new();

    // Simple LCG PRNG (deterministic, fast)
    let mut rng_state = seed;
    let mut next_f64 = || -> f64 {
        rng_state = rng_state.wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (rng_state >> 33) as f64 / (1u64 << 31) as f64
    };

    for tt in 0..t {
        let next_t = (tt + 1) % t;
        for x in 0..l {
            let u = tt * l + x;

            // Vertical edge (always, sign +1)
            let v_up = next_t * l + x;
            let edge = (u.min(v_up), u.max(v_up));
            if seen.insert(edge) {
                edges.push(edge);
                signs.push(1i8);
            }

            // Right hop (probabilistic, sign -1)
            if next_f64() < p_hop {
                let next_x = (x + 1) % l;
                let v_hop = next_t * l + next_x;
                let edge = (u.min(v_hop), u.max(v_hop));
                if seen.insert(edge) {
                    edges.push(edge);
                    signs.push(-1i8);
                }
            }

            // Diagonal hop for triangular lattice (sign -1)
            if triangular && next_f64() < p_hop * 0.5 {
                let next_x = (x + 2) % l;
                let v_diag = next_t * l + next_x;
                let edge = (u.min(v_diag), u.max(v_diag));
                if seen.insert(edge) {
                    edges.push(edge);
                    signs.push(-1i8);
                }
            }
        }
    }

    let graph = Z2WorldlineGraph::new(num_vertices, edges, signs);
    graph.frustration_analysis()
}

// ============================================================================
// Lattice builders: (Lx, Ly, T, p_hop, seed) → FrustrationAnalysis
// ============================================================================

use std::collections::HashSet;

fn add_edge(
    edges: &mut Vec<(usize, usize)>,
    signs: &mut Vec<i8>,
    seen: &mut HashSet<(usize, usize)>,
    u: usize,
    v: usize,
    sign: i8,
) {
    let e = (u.min(v), u.max(v));
    if seen.insert(e) {
        edges.push(e);
        signs.push(sign);
    }
}

/// LCG PRNG: state is updated in place, returns next f64 in [0, 1).
fn next_f64(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    (*state >> 33) as f64 / (1u64 << 31) as f64
}

/// Square lattice (2D, bipartite). Lx × Ly sites, T time slices.
#[pyfunction]
#[pyo3(signature = (lx, ly, t, p_hop, seed=42))]
pub fn frustration_square(lx: usize, ly: usize, t: usize, p_hop: f64, seed: u64) -> FrustrationAnalysis {
    let nv = lx * ly * t;
    let mut edges = Vec::new();
    let mut signs = Vec::new();
    let mut seen = HashSet::new();
    let mut rng = seed;
    let idx = |x: usize, y: usize, tt: usize| tt * (lx * ly) + y * lx + x;

    for tt in 0..t {
        let nt = (tt + 1) % t;
        for y in 0..ly {
            for x in 0..lx {
                let u = idx(x, y, tt);
                add_edge(&mut edges, &mut signs, &mut seen, u, idx(x, y, nt), 1);
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, u, idx((x + 1) % lx, y, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, u, idx(x, (y + 1) % ly, nt), -1);
                }
            }
        }
    }
    Z2WorldlineGraph::new(nv, edges, signs).frustration_analysis()
}

/// Honeycomb lattice (bipartite). Lx × Ly unit cells (2 sites each), T time slices.
#[pyfunction]
#[pyo3(signature = (lx, ly, t, p_hop, seed=42))]
pub fn frustration_honeycomb(lx: usize, ly: usize, t: usize, p_hop: f64, seed: u64) -> FrustrationAnalysis {
    let nv = lx * ly * 2 * t;
    let mut edges = Vec::new();
    let mut signs = Vec::new();
    let mut seen = HashSet::new();
    let mut rng = seed;
    let idx = |x: usize, y: usize, sub: usize, tt: usize| tt * (lx * ly * 2) + y * (lx * 2) + x * 2 + sub;

    for tt in 0..t {
        let nt = (tt + 1) % t;
        for y in 0..ly {
            for x in 0..lx {
                let a = idx(x, y, 0, tt);
                let b = idx(x, y, 1, tt);
                add_edge(&mut edges, &mut signs, &mut seen, a, idx(x, y, 0, nt), 1);
                add_edge(&mut edges, &mut signs, &mut seen, b, idx(x, y, 1, nt), 1);
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, a, idx(x, y, 1, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, b, idx((x + 1) % lx, y, 0, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, b, idx(x, (y + 1) % ly, 0, nt), -1);
                }
            }
        }
    }
    Z2WorldlineGraph::new(nv, edges, signs).frustration_analysis()
}

/// Triangular lattice (non-bipartite). Square + diagonal hops → 3-cycles.
#[pyfunction]
#[pyo3(signature = (lx, ly, t, p_hop, seed=42))]
pub fn frustration_triangular(lx: usize, ly: usize, t: usize, p_hop: f64, seed: u64) -> FrustrationAnalysis {
    let nv = lx * ly * t;
    let mut edges = Vec::new();
    let mut signs = Vec::new();
    let mut seen = HashSet::new();
    let mut rng = seed;
    let idx = |x: usize, y: usize, tt: usize| tt * (lx * ly) + y * lx + x;

    for tt in 0..t {
        let nt = (tt + 1) % t;
        for y in 0..ly {
            for x in 0..lx {
                let u = idx(x, y, tt);
                add_edge(&mut edges, &mut signs, &mut seen, u, idx(x, y, nt), 1);
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, u, idx((x + 1) % lx, y, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, u, idx(x, (y + 1) % ly, nt), -1);
                }
                if next_f64(&mut rng) < p_hop * 0.5 {
                    add_edge(&mut edges, &mut signs, &mut seen, u, idx((x + 1) % lx, (y + 1) % ly, nt), -1);
                }
            }
        }
    }
    Z2WorldlineGraph::new(nv, edges, signs).frustration_analysis()
}

/// Kagome lattice (non-bipartite). Lx × Ly unit cells (3 sites each), corner-sharing triangles.
#[pyfunction]
#[pyo3(signature = (lx, ly, t, p_hop, seed=42))]
pub fn frustration_kagome(lx: usize, ly: usize, t: usize, p_hop: f64, seed: u64) -> FrustrationAnalysis {
    let nv = lx * ly * 3 * t;
    let mut edges = Vec::new();
    let mut signs = Vec::new();
    let mut seen = HashSet::new();
    let mut rng = seed;
    let idx = |x: usize, y: usize, sub: usize, tt: usize| tt * (lx * ly * 3) + y * (lx * 3) + x * 3 + sub;

    for tt in 0..t {
        let nt = (tt + 1) % t;
        for y in 0..ly {
            for x in 0..lx {
                let s0 = idx(x, y, 0, tt);
                let s1 = idx(x, y, 1, tt);
                let s2 = idx(x, y, 2, tt);
                for sub in 0..3 {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, sub, tt), idx(x, y, sub, nt), 1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, s0, idx(x, y, 1, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, s1, idx(x, y, 2, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, s2, idx(x, y, 0, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, s1, idx((x + 1) % lx, y, 0, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, s2, idx(x, (y + 1) % ly, 0, nt), -1);
                }
            }
        }
    }
    Z2WorldlineGraph::new(nv, edges, signs).frustration_analysis()
}

/// Square-octagon (4-8-8) lattice (bipartite). Lx × Ly unit cells (4 sites each).
#[pyfunction]
#[pyo3(signature = (lx, ly, t, p_hop, seed=42))]
pub fn frustration_square_octagon(lx: usize, ly: usize, t: usize, p_hop: f64, seed: u64) -> FrustrationAnalysis {
    let nv = lx * ly * 4 * t;
    let mut edges = Vec::new();
    let mut signs = Vec::new();
    let mut seen = HashSet::new();
    let mut rng = seed;
    let idx = |x: usize, y: usize, sub: usize, tt: usize| tt * (lx * ly * 4) + y * (lx * 4) + x * 4 + sub;

    for tt in 0..t {
        let nt = (tt + 1) % t;
        for y in 0..ly {
            for x in 0..lx {
                for sub in 0..4 {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, sub, tt), idx(x, y, sub, nt), 1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, 0, tt), idx(x, y, 1, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, 1, tt), idx(x, y, 2, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, 2, tt), idx(x, y, 3, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, 3, tt), idx(x, y, 0, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, 1, tt), idx((x + 1) % lx, y, 0, nt), -1);
                }
                if next_f64(&mut rng) < p_hop {
                    add_edge(&mut edges, &mut signs, &mut seen, idx(x, y, 2, tt), idx(x, (y + 1) % ly, 3, nt), -1);
                }
            }
        }
    }
    Z2WorldlineGraph::new(nv, edges, signs).frustration_analysis()
}

// ============================================================================
// Sign-Magic Bridge: Connecting Z₂ Frustration to Stabilizer Entropy
// ============================================================================

/// Full sign-magic bridge diagnostic.
///
/// Computes both the Z₂ frustration (topological obstruction) and the
/// magic gap (resource cost), then reports their relationship.
#[pyclass]
#[derive(Clone, Debug)]
pub struct SignMagicBridgeResult {
    #[pyo3(get)]
    pub frustration_index: f64,
    #[pyo3(get)]
    pub magic_gap_mean: f64,
    #[pyo3(get)]
    pub magic_gap_std: f64,
    #[pyo3(get)]
    pub beta_1: usize,
    #[pyo3(get)]
    pub n_frustrated: usize,
    #[pyo3(get)]
    pub predicted_avg_sign: f64,
    #[pyo3(get)]
    pub subspace_dim: usize,
    #[pyo3(get)]
    pub total_dim: usize,
}

/// Compute the sign-magic bridge for a fermion system.
///
/// n_fermions: number of fermion sites (= number of qubits)
/// l, t, p_hop: worldline graph parameters
/// triangular: non-bipartite lattice?
/// n_samples: MC samples for magic gap estimation
#[pyfunction]
#[pyo3(signature = (n_fermions, l, t, p_hop, triangular=false, n_samples=100, seed=42))]
pub fn compute_sign_magic_bridge(
    n_fermions: usize,
    l: usize,
    t: usize,
    p_hop: f64,
    triangular: bool,
    n_samples: usize,
    seed: u64,
) -> SignMagicBridgeResult {
    // Z₂ frustration
    let frust = compute_frustration(l, t, p_hop, triangular, seed);

    // Magic gap (JW half-filling)
    let basis = half_filling_basis(n_fermions);
    let (mg_mean, mg_std) = if n_fermions <= 6 {
        mc_magic_gap_jw(n_fermions, n_samples)
    } else {
        // For large systems, use analytic approximation
        let d_small = basis.len();
        let n_small_qubits = (d_small as f64).log2().ceil() as usize;
        let ext_ase = avg_se_multiqubit(1 << n_fermions);
        let int_ase = avg_se_multiqubit(1 << n_small_qubits);
        (ext_ase - int_ase, 0.0)
    };

    SignMagicBridgeResult {
        frustration_index: frust.frustration_fraction,
        magic_gap_mean: mg_mean,
        magic_gap_std: mg_std,
        beta_1: frust.beta_1,
        n_frustrated: frust.n_frustrated,
        predicted_avg_sign: frust.predicted_avg_sign,
        subspace_dim: basis.len(),
        total_dim: 1 << n_fermions,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn approx(a: f64, b: f64, tol: f64) -> bool { (a - b).abs() < tol }

    // --- Stabilizer states have M = 0 ---

    #[test]
    fn test_se_zero_state() {
        let state = vec![C64::new(1.0, 0.0), C64::ZERO];
        assert!(approx(qubit_se(&state, 1), 0.0, 1e-10));
    }

    #[test]
    fn test_se_plus_state() {
        let s = 1.0 / 2.0_f64.sqrt();
        let state = vec![C64::new(s, 0.0), C64::new(s, 0.0)];
        assert!(approx(qubit_se(&state, 1), 0.0, 1e-10));
    }

    #[test]
    fn test_se_bell_state() {
        let s = 1.0 / 2.0_f64.sqrt();
        let state = vec![C64::new(s, 0.0), C64::ZERO, C64::ZERO, C64::new(s, 0.0)];
        assert!(approx(qubit_se(&state, 2), 0.0, 1e-10));
    }

    // --- Magic states have M > 0 ---

    #[test]
    fn test_se_t_state_has_magic() {
        let s = 1.0 / 2.0_f64.sqrt();
        let state = vec![C64::new(s, 0.0), C64::from_polar(s, PI / 4.0)];
        let se = qubit_se(&state, 1);
        assert!(se > 0.01, "T-state SE = {}", se);
    }

    #[test]
    fn test_se_non_negative() {
        for _ in 0..20 {
            let state = haar_random_state(4);
            let se = qubit_se(&state, 2);
            assert!(se >= -1e-10, "SE must be ≥ 0: {}", se);
        }
    }

    // --- Qudit SE ---

    #[test]
    fn test_qudit_basis_state_se_zero() {
        let mut state = vec![C64::ZERO; 3];
        state[0] = C64::new(1.0, 0.0);
        assert!(approx(qudit_se(&state, 3), 0.0, 1e-10));
    }

    #[test]
    fn test_qudit_d2_matches_qubit() {
        for _ in 0..10 {
            let state = haar_random_state(2);
            let sq = qubit_se(&state, 1);
            let sd = qudit_se(&state, 2);
            assert!(approx(sq, sd, 1e-10), "qubit={sq} qudit={sd}");
        }
    }

    // --- Analytical formulas ---

    #[test]
    fn test_avg_se_1_qubit() {
        assert!(approx(avg_se_multiqubit(2), 0.2, 1e-10));
    }

    #[test]
    fn test_avg_se_2_qubits() {
        assert!(approx(avg_se_multiqubit(4), 3.0 / 7.0, 1e-10));
    }

    #[test]
    fn test_avg_se_qudit_d4_even() {
        assert!(approx(avg_se_qudit(4), 17.0 / 35.0, 1e-10));
    }

    #[test]
    fn test_avg_se_qudit_d3_odd() {
        assert!(approx(avg_se_qudit(3), 2.0 / 5.0, 1e-10));
    }

    #[test]
    fn test_theoretical_gap_422_qubit_is_zero() {
        // Extrinsic (4-qubit) avg SE of [[4,2,2]] = intrinsic (2-qubit) avg SE
        let ext = 3.0 / 7.0; // proven in paper
        let int = avg_se_multiqubit(4);
        assert!(approx(ext - int, 0.0, 1e-10));
    }

    #[test]
    fn test_theoretical_gap_422_qudit_negative() {
        let ext = 3.0 / 7.0;
        let int = avg_se_qudit(4);
        let gap = ext - int;
        assert!(approx(gap, -2.0 / 35.0, 1e-10), "gap = {gap}");
    }

    // --- [[4,2,2]] embedding ---

    #[test]
    fn test_422_preserves_norm() {
        for _ in 0..10 {
            let state = haar_random_state(4);
            let big = embed_422(&state);
            let norm: f64 = big.iter().map(|z| z.norm_sq()).sum();
            assert!(approx(norm, 1.0, 1e-10), "norm = {norm}");
        }
    }

    #[test]
    fn test_422_codeword_is_stabilizer() {
        let state = vec![C64::new(1.0, 0.0), C64::ZERO, C64::ZERO, C64::ZERO];
        let big = embed_422(&state);
        let se = qubit_se(&big, 4);
        assert!(approx(se, 0.0, 1e-10), "|00_L⟩ SE = {se}");
    }

    // --- Monte Carlo convergence ---

    #[test]
    fn test_mc_avg_se_1_qubit() {
        let mean = mc_avg_se_qubit(1, 1000);
        assert!(approx(mean, 0.2, 0.04), "MC 1-qubit avg = {mean}");
    }

    #[test]
    fn test_mc_avg_se_2_qubits() {
        let mean = mc_avg_se_qubit(2, 1000);
        let expected = 3.0 / 7.0;
        assert!(approx(mean, expected, 0.04), "MC 2-qubit avg = {mean}");
    }

    #[test]
    fn test_mc_magic_gap_422_qubit_zero() {
        let (mean, _) = mc_magic_gap_422(500, "qubit");
        assert!(approx(mean, 0.0, 0.04), "MC qubit gap = {mean}");
    }

    #[test]
    fn test_mc_magic_gap_422_qudit_negative() {
        let (mean, _) = mc_magic_gap_422(500, "qudit");
        let expected = -2.0 / 35.0;
        assert!(approx(mean, expected, 0.04), "MC qudit gap = {mean} vs {expected}");
    }

    // --- Jordan-Wigner Half-Filling ---

    #[test]
    fn test_half_filling_basis_4_qubits() {
        let basis = half_filling_basis(4);
        // C(4,2) = 6 states with exactly 2 bits set
        assert_eq!(basis.len(), 6);
        for &k in &basis {
            assert_eq!(k.count_ones(), 2);
        }
    }

    #[test]
    fn test_jw_embed_preserves_norm() {
        for _ in 0..10 {
            let state = haar_random_state(6); // C(4,2)=6
            let big = embed_jw_half(&state, 4);
            let norm: f64 = big.iter().map(|z| z.norm_sq()).sum();
            assert!(approx(norm, 1.0, 1e-10), "JW norm = {norm}");
        }
    }

    // --- Z₂ Frustration ---

    #[test]
    fn test_bipartite_zero_frustration() {
        // 1D chain is bipartite → zero frustration for any p_hop
        let result = compute_frustration(4, 8, 0.5, false, 42);
        assert_eq!(result.n_frustrated, 0, "Bipartite must have zero frustration");
        assert!(result.beta_1 > 0, "Should have cycles");
    }

    #[test]
    fn test_triangular_has_frustration() {
        // Triangular lattice has odd cycles → must have frustration
        let result = compute_frustration(6, 8, 0.7, true, 42);
        assert!(result.n_frustrated > 0, "Triangular must have frustration");
    }

    #[test]
    fn test_no_hops_no_frustration() {
        let result = compute_frustration(4, 8, 0.0, false, 42);
        assert_eq!(result.n_frustrated, 0);
    }

    // --- Lattice builders (Lx, Ly, T, p_hop, seed) ---

    #[test]
    fn test_lattice_square_bipartite_zero_frustration() {
        // Must use even dimensions: odd Lx or Ly with PBC creates odd-length
        // spatial cycles (e.g. 0→1→2→0 on a 3-ring), breaking bipartiteness.
        let r = frustration_square(4, 4, 4, 0.5, 42);
        assert_eq!(r.n_frustrated, 0, "Square with even dims is bipartite");
        assert!(r.beta_1 > 0);
    }

    #[test]
    fn test_lattice_honeycomb_bipartite_zero_frustration() {
        let r = frustration_honeycomb(2, 2, 4, 0.5, 42);
        assert_eq!(r.n_frustrated, 0, "Honeycomb is bipartite");
    }

    #[test]
    fn test_lattice_triangular_has_frustration() {
        let r = frustration_triangular(3, 3, 4, 0.6, 42);
        assert!(r.n_frustrated > 0, "Triangular has 3-cycles");
    }

    #[test]
    fn test_lattice_kagome_has_frustration() {
        let r = frustration_kagome(2, 2, 4, 0.5, 42);
        assert!(r.n_frustrated > 0, "Kagome has triangles");
    }

    #[test]
    fn test_lattice_square_octagon_bipartite_zero_frustration() {
        let r = frustration_square_octagon(2, 2, 4, 0.5, 42);
        assert_eq!(r.n_frustrated, 0, "Square-octagon is bipartite");
    }
}
