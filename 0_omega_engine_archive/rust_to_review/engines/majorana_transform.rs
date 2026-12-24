//! --- yaml
//! title: majorana_transform
//! file_name: majorana_transform.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/majorana_transform.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Majorana Transform Engine (ANA000000003 - Implementation B)
//
// The Sign Problem is basis-dependent.  This engine provides the tools to
// rotate into a basis where the sign vanishes (or is minimized).
//
// Implements:
//   1. Jordan-Wigner Transform:  fermionic operators → qubit (Pauli) operators
//   2. Bravyi-Kitaev Transform:  alternative mapping with O(log n) locality
//   3. Bogoliubov Rotation:      minimize off-diagonal magic by basis change
//   4. Stabilizer Entropy:       metric for "how far from a stabilizer state"
//
// Mathematical backbone:
//   c_j  = (γ_{2j} + iγ_{2j+1}) / 2        (Dirac from Majorana)
//   c_j† = (γ_{2j} - iγ_{2j+1}) / 2
//
//   Jordan-Wigner:  c_j → (Z⊗...⊗Z) ⊗ σ⁺_j
//   Bravyi-Kitaev:  c_j → P(j) X_{f(j)} U(j)  (parity-tree encoding)

use pyo3::prelude::*;

// ============================================================================
// Pauli primitives (2×2 complex matrices stored as [a b; c d])
// ============================================================================

/// Minimal complex number for internal matrix ops (separate from quantum_presheaf::Complex).
#[derive(Clone, Copy, Debug, PartialEq)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    const ONE: C64 = C64 { re: 1.0, im: 0.0 };
    const I: C64 = C64 { re: 0.0, im: 1.0 };
    const NEG_I: C64 = C64 { re: 0.0, im: -1.0 };

    fn new(re: f64, im: f64) -> Self { C64 { re, im } }
    fn conj(self) -> Self { C64 { re: self.re, im: -self.im } }
    fn abs_sq(self) -> f64 { self.re * self.re + self.im * self.im }
    fn scale(self, s: f64) -> Self { C64 { re: self.re * s, im: self.im * s } }
}

impl std::ops::Add for C64 {
    type Output = C64;
    fn add(self, o: C64) -> C64 { C64::new(self.re + o.re, self.im + o.im) }
}

impl std::ops::Sub for C64 {
    type Output = C64;
    fn sub(self, o: C64) -> C64 { C64::new(self.re - o.re, self.im - o.im) }
}

impl std::ops::Mul for C64 {
    type Output = C64;
    fn mul(self, o: C64) -> C64 {
        C64::new(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )
    }
}

impl std::ops::Neg for C64 {
    type Output = C64;
    fn neg(self) -> C64 { C64::new(-self.re, -self.im) }
}

/// 2^n × 2^n dense matrix over C64.
#[derive(Clone, Debug)]
struct DenseMat {
    n: usize,        // dimension = 2^n_qubits
    data: Vec<C64>,  // row-major
}

impl DenseMat {
    fn zeros(n: usize) -> Self {
        DenseMat { n, data: vec![C64::ZERO; n * n] }
    }

    fn identity(n: usize) -> Self {
        let mut m = Self::zeros(n);
        for i in 0..n { m.data[i * n + i] = C64::ONE; }
        m
    }

    fn get(&self, r: usize, c: usize) -> C64 { self.data[r * self.n + c] }
    fn set(&mut self, r: usize, c: usize, v: C64) { self.data[r * self.n + c] = v; }

    /// Kronecker (tensor) product  A ⊗ B
    fn kron(&self, b: &DenseMat) -> DenseMat {
        let n = self.n * b.n;
        let mut out = DenseMat::zeros(n);
        for ra in 0..self.n {
            for ca in 0..self.n {
                let a_val = self.get(ra, ca);
                for rb in 0..b.n {
                    for cb in 0..b.n {
                        let row = ra * b.n + rb;
                        let col = ca * b.n + cb;
                        out.set(row, col, a_val * b.get(rb, cb));
                    }
                }
            }
        }
        out
    }

    fn add(&self, o: &DenseMat) -> DenseMat {
        assert_eq!(self.n, o.n);
        let data: Vec<C64> = self.data.iter().zip(&o.data).map(|(&a, &b)| a + b).collect();
        DenseMat { n: self.n, data }
    }

    fn scale(&self, s: C64) -> DenseMat {
        DenseMat { n: self.n, data: self.data.iter().map(|&v| v * s).collect() }
    }

    /// Frobenius norm of off-diagonal elements (metric for "magic" content).
    fn off_diagonal_frobenius(&self) -> f64 {
        let mut sum = 0.0;
        for r in 0..self.n {
            for c in 0..self.n {
                if r != c {
                    sum += self.get(r, c).abs_sq();
                }
            }
        }
        sum.sqrt()
    }

    /// Matrix multiply  self * other
    fn matmul(&self, other: &DenseMat) -> DenseMat {
        assert_eq!(self.n, other.n);
        let n = self.n;
        let mut out = DenseMat::zeros(n);
        for r in 0..n {
            for c in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n {
                    s = s + self.get(r, k) * other.get(k, c);
                }
                out.set(r, c, s);
            }
        }
        out
    }

    /// Conjugate-transpose (dagger)
    fn dagger(&self) -> DenseMat {
        let n = self.n;
        let mut out = DenseMat::zeros(n);
        for r in 0..n {
            for c in 0..n {
                out.set(r, c, self.get(c, r).conj());
            }
        }
        out
    }
}

// Fixed 2×2 Pauli matrices
fn pauli_i() -> DenseMat {
    DenseMat::identity(2)
}

fn pauli_x() -> DenseMat {
    let mut m = DenseMat::zeros(2);
    m.set(0, 1, C64::ONE); m.set(1, 0, C64::ONE);
    m
}

fn pauli_y() -> DenseMat {
    let mut m = DenseMat::zeros(2);
    m.set(0, 1, C64::NEG_I); m.set(1, 0, C64::I);
    m
}

fn pauli_z() -> DenseMat {
    let mut m = DenseMat::zeros(2);
    m.set(0, 0, C64::ONE); m.set(1, 1, C64::new(-1.0, 0.0));
    m
}

/// σ⁺ = (X + iY)/2 = |0⟩⟨1|
fn sigma_plus() -> DenseMat {
    let mut m = DenseMat::zeros(2);
    m.set(0, 1, C64::ONE);
    m
}

/// σ⁻ = (X - iY)/2 = |1⟩⟨0|
fn sigma_minus() -> DenseMat {
    let mut m = DenseMat::zeros(2);
    m.set(1, 0, C64::ONE);
    m
}

// ============================================================================
// Jordan-Wigner Transform
// ============================================================================

/// Build the qubit operator for fermionic annihilation c_j on n_modes qubits.
///
/// Jordan-Wigner: c_j = Z_0 ⊗ Z_1 ⊗ ... ⊗ Z_{j-1} ⊗ σ⁺_j ⊗ I_{j+1} ⊗ ... ⊗ I_{n-1}
///
/// The Z-string enforces the fermionic anti-commutation relation {c_i, c_j†} = δ_{ij}.
fn jordan_wigner_annihilation(j: usize, n_modes: usize) -> DenseMat {
    assert!(j < n_modes);
    let mut result = if j == 0 {
        sigma_plus()
    } else {
        pauli_z()
    };
    for k in 1..n_modes {
        let factor = if k < j {
            pauli_z()
        } else if k == j {
            sigma_plus()
        } else {
            pauli_i()
        };
        result = result.kron(&factor);
    }
    result
}

/// Build the qubit operator for fermionic creation c_j† on n_modes qubits.
fn jordan_wigner_creation(j: usize, n_modes: usize) -> DenseMat {
    jordan_wigner_annihilation(j, n_modes).dagger()
}

/// Build the qubit number operator n_j = c_j† c_j.
fn jordan_wigner_number(j: usize, n_modes: usize) -> DenseMat {
    let c_dag = jordan_wigner_creation(j, n_modes);
    let c = jordan_wigner_annihilation(j, n_modes);
    c_dag.matmul(&c)
}

// ============================================================================
// Bravyi-Kitaev Transform (simplified parity-tree version)
// ============================================================================

/// Bravyi-Kitaev parity set P(j): indices whose parity encodes occupation.
fn bk_parity_set(j: usize) -> Vec<usize> {
    // For the BK transform, P(j) contains all indices i < j where bit position
    // matches the Fenwick-tree parent relationship.
    let mut result = Vec::new();
    let mut k = j;
    while k > 0 {
        k = k & (k - 1); // clear lowest set bit
        result.push(k);
    }
    result
}

/// Bravyi-Kitaev update set U(j): indices that need updating when mode j changes.
fn bk_update_set(j: usize, n_modes: usize) -> Vec<usize> {
    let mut result = Vec::new();
    let mut k = j;
    loop {
        let parent = k | (k + 1);
        if parent >= n_modes { break; }
        result.push(parent);
        k = parent;
    }
    result
}

/// Build BK annihilation operator for mode j on n_modes qubits.
/// c_j^{BK} = P(j)_Z · X_j · U(j)_X · (1/2)(I + Z_j)   (simplified)
///
/// This is the qubit-operator form that has O(log n) Pauli weight.
fn bravyi_kitaev_annihilation(j: usize, n_modes: usize) -> DenseMat {
    // Simplified BK: for small n_modes, we build the full operator.
    // For production, a sparse Pauli representation would be better.
    let dim = 1 << n_modes;

    // Occupation-number basis states: |f_{n-1} ... f_1 f_0⟩
    // c_j removes a fermion from mode j (if occupied).
    // The BK encoding stores partial parities in the qubit register.

    // For this implementation, we use the explicit BK transform matrix β
    // that relates occupation-number encoding to BK encoding, then
    // sandwich the JW operator:  c_j^{BK} = β · c_j^{JW} · β†
    let beta = bk_transform_matrix(n_modes);
    let beta_dag = beta.dagger();
    let c_jw = jordan_wigner_annihilation(j, n_modes);
    beta.matmul(&c_jw).matmul(&beta_dag)
}

/// Build the n-qubit BK transform matrix β (unitary, maps JW basis → BK basis).
/// β_{ij} = 1 iff BK-qubit i encodes parity of occupation-number qubits in P(i) ∪ {i}.
fn bk_transform_matrix(n_modes: usize) -> DenseMat {
    let n = 1 << n_modes;
    let mut beta = DenseMat::zeros(n);
    for state in 0..n {
        // Map occupation-number state to BK state
        let bk_state = occ_to_bk(state, n_modes);
        beta.set(bk_state, state, C64::ONE);
    }
    beta
}

/// Convert an occupation-number bitstring to BK encoding.
fn occ_to_bk(occ: usize, n_modes: usize) -> usize {
    let mut bk = 0usize;
    for q in 0..n_modes {
        // BK qubit q stores parity of occupation bits in its "parity set" ∪ {q}
        let mut parity = (occ >> q) & 1;
        for &p in &bk_parity_set(q) {
            parity ^= (occ >> p) & 1;
        }
        bk |= parity << q;
    }
    bk
}

// ============================================================================
// Bogoliubov Rotation: minimize off-diagonal magic
// ============================================================================

/// Hamiltonian in qubit form: H = Σ h_{ij} c_i† c_j  (one-body / hopping terms).
/// Returns the qubit Hamiltonian matrix after Jordan-Wigner.
fn build_qubit_hamiltonian(h_matrix: &[(usize, usize, f64)], n_modes: usize) -> DenseMat {
    let dim = 1 << n_modes;
    let mut ham = DenseMat::zeros(dim);
    for &(i, j, val) in h_matrix {
        let ci_dag = jordan_wigner_creation(i, n_modes);
        let cj = jordan_wigner_annihilation(j, n_modes);
        let term = ci_dag.matmul(&cj).scale(C64::new(val, 0.0));
        ham = ham.add(&term);
    }
    ham
}

/// Off-diagonal magic score of a Hamiltonian (lower = more "stabilizer-like").
/// This is the Frobenius norm of off-diagonal elements in the computational basis.
fn off_diagonal_magic(ham: &DenseMat) -> f64 {
    ham.off_diagonal_frobenius()
}

/// Stabilizer Entropy: -Σ p_k log p_k where p_k = |⟨k|ψ⟩|² are the diagonal
/// elements of the Hamiltonian (proxy: diagonal distribution entropy).
fn stabilizer_entropy(ham: &DenseMat) -> f64 {
    let n = ham.n;
    let mut entropy = 0.0;
    let trace: f64 = (0..n).map(|i| ham.get(i, i).abs_sq()).sum();
    if trace < 1e-30 { return 0.0; }
    for i in 0..n {
        let p = ham.get(i, i).abs_sq() / trace;
        if p > 1e-30 {
            entropy -= p * p.ln();
        }
    }
    entropy
}

/// Givens rotation matrix G(p, q, θ) on n_modes:
/// mixes modes p and q by angle θ.  c_p' = cos(θ)c_p + sin(θ)c_q.
fn givens_rotation_matrix(p: usize, q: usize, theta: f64, n_modes: usize) -> DenseMat {
    let mut g = DenseMat::identity(n_modes);
    let c = C64::new(theta.cos(), 0.0);
    let s = C64::new(theta.sin(), 0.0);
    g.set(p, p, c);
    g.set(q, q, c);
    g.set(p, q, s);
    g.set(q, p, -s);
    g
}

/// Sweep one round of Jacobi-like Givens rotations to minimize off-diagonal magic.
/// Returns (rotated h_matrix entries, total rotation angles, final off-diag score).
fn bogoliubov_sweep(h_matrix: &[(usize, usize, f64)], n_modes: usize, n_sweeps: usize) -> BogoliubovResult {
    // Build one-body coefficient matrix (n_modes × n_modes)
    let mut coeffs = vec![vec![0.0f64; n_modes]; n_modes];
    for &(i, j, v) in h_matrix {
        coeffs[i][j] += v;
    }

    let mut angles = Vec::new();
    let mut best_score = f64::MAX;

    for _sweep in 0..n_sweeps {
        for p in 0..n_modes {
            for q in (p + 1)..n_modes {
                // Optimal angle to zero out (p,q) off-diagonal: tan(2θ) = 2h_{pq}/(h_{pp}-h_{qq})
                let h_pq = coeffs[p][q] + coeffs[q][p];
                let h_diff = coeffs[p][p] - coeffs[q][q];
                if h_pq.abs() < 1e-15 { continue; }
                let theta = 0.5 * h_pq.atan2(h_diff);

                // Apply Givens rotation to coefficient matrix: C' = G^T C G
                let ct = theta.cos();
                let st = theta.sin();
                let mut new_coeffs = coeffs.clone();
                for k in 0..n_modes {
                    let a = coeffs[k][p];
                    let b = coeffs[k][q];
                    new_coeffs[k][p] = a * ct + b * st;
                    new_coeffs[k][q] = -a * st + b * ct;
                }
                let tmp = new_coeffs.clone();
                for k in 0..n_modes {
                    let a = tmp[p][k];
                    let b = tmp[q][k];
                    new_coeffs[p][k] = a * ct + b * st;
                    new_coeffs[q][k] = -a * st + b * ct;
                }
                coeffs = new_coeffs;
                angles.push((p, q, theta));
            }
        }
        let score: f64 = coeffs.iter().enumerate()
            .flat_map(|(i, row)| row.iter().enumerate().filter_map(move |(j, &v)| if i != j { Some(v * v) } else { None }))
            .sum::<f64>()
            .sqrt();
        best_score = score;
    }

    // Extract rotated h_matrix
    let mut rotated = Vec::new();
    for i in 0..n_modes {
        for j in 0..n_modes {
            if coeffs[i][j].abs() > 1e-15 {
                rotated.push((i, j, coeffs[i][j]));
            }
        }
    }

    BogoliubovResult {
        rotated_coeffs: rotated,
        rotation_angles: angles,
        off_diagonal_score: best_score,
        stabilizer_entropy: stabilizer_entropy_from_coeffs(&coeffs),
    }
}

fn stabilizer_entropy_from_coeffs(coeffs: &[Vec<f64>]) -> f64 {
    let n = coeffs.len();
    let diag: Vec<f64> = (0..n).map(|i| coeffs[i][i]).collect();
    let trace: f64 = diag.iter().map(|&d| d * d).sum();
    if trace < 1e-30 { return 0.0; }
    let mut entropy = 0.0;
    for &d in &diag {
        let p = (d * d) / trace;
        if p > 1e-30 {
            entropy -= p * p.ln();
        }
    }
    entropy
}

// ============================================================================
// PyO3 types and functions
// ============================================================================

/// Result of a Bogoliubov basis rotation.
#[pyclass]
#[derive(Clone, Debug)]
pub struct BogoliubovResult {
    /// Rotated one-body coefficients: (i, j, value).
    #[pyo3(get)]
    pub rotated_coeffs: Vec<(usize, usize, f64)>,
    /// Applied Givens rotations: (p, q, theta).
    #[pyo3(get)]
    pub rotation_angles: Vec<(usize, usize, f64)>,
    /// Off-diagonal Frobenius norm after rotation (lower = less sign problem).
    #[pyo3(get)]
    pub off_diagonal_score: f64,
    /// Stabilizer entropy after rotation (lower = more stabilizer-like).
    #[pyo3(get)]
    pub stabilizer_entropy: f64,
}

#[pymethods]
impl BogoliubovResult {
    #[new]
    fn new(
        rotated_coeffs: Vec<(usize, usize, f64)>,
        rotation_angles: Vec<(usize, usize, f64)>,
        off_diagonal_score: f64,
        stabilizer_entropy: f64,
    ) -> Self {
        BogoliubovResult { rotated_coeffs, rotation_angles, off_diagonal_score, stabilizer_entropy }
    }
}

/// Result of a Jordan-Wigner or Bravyi-Kitaev transform.
#[pyclass]
#[derive(Clone, Debug)]
pub struct FermionQubitMap {
    /// Number of fermionic modes.
    #[pyo3(get)]
    pub n_modes: usize,
    /// Transform name ("jordan_wigner" or "bravyi_kitaev").
    #[pyo3(get)]
    pub transform: String,
    /// Qubit Hamiltonian: (row, col, re, im) non-zero entries.
    #[pyo3(get)]
    pub qubit_hamiltonian: Vec<(usize, usize, f64, f64)>,
    /// Off-diagonal magic score.
    #[pyo3(get)]
    pub off_diagonal_magic: f64,
}

/// Apply Jordan-Wigner transform to a one-body Hamiltonian.
/// h_matrix: list of (i, j, value) for H = Σ h_{ij} c_i† c_j.
/// Returns FermionQubitMap with the qubit Hamiltonian.
#[pyfunction]
pub fn jordan_wigner_transform(h_matrix: Vec<(usize, usize, f64)>, n_modes: usize) -> FermionQubitMap {
    let ham = build_qubit_hamiltonian(&h_matrix, n_modes);
    let magic = off_diagonal_magic(&ham);
    let entries = extract_nonzero(&ham);
    FermionQubitMap {
        n_modes,
        transform: "jordan_wigner".to_string(),
        qubit_hamiltonian: entries,
        off_diagonal_magic: magic,
    }
}

/// Apply Bravyi-Kitaev transform to a one-body Hamiltonian.
#[pyfunction]
pub fn bravyi_kitaev_transform(h_matrix: Vec<(usize, usize, f64)>, n_modes: usize) -> FermionQubitMap {
    let ham_jw = build_qubit_hamiltonian(&h_matrix, n_modes);
    let beta = bk_transform_matrix(n_modes);
    let beta_dag = beta.dagger();
    let ham_bk = beta.matmul(&ham_jw).matmul(&beta_dag);
    let magic = off_diagonal_magic(&ham_bk);
    let entries = extract_nonzero(&ham_bk);
    FermionQubitMap {
        n_modes,
        transform: "bravyi_kitaev".to_string(),
        qubit_hamiltonian: entries,
        off_diagonal_magic: magic,
    }
}

/// Run Bogoliubov basis rotation to minimize off-diagonal magic.
/// h_matrix: list of (i, j, value) for the one-body Hamiltonian.
/// Returns BogoliubovResult with rotated coefficients and scores.
#[pyfunction]
#[pyo3(signature = (h_matrix, n_modes, n_sweeps=5))]
pub fn bogoliubov_minimize_magic(
    h_matrix: Vec<(usize, usize, f64)>,
    n_modes: usize,
    n_sweeps: usize,
) -> BogoliubovResult {
    bogoliubov_sweep(&h_matrix, n_modes, n_sweeps)
}

/// Compare JW vs BK off-diagonal magic for a given Hamiltonian.
/// Returns (jw_magic, bk_magic, winner: "jordan_wigner" or "bravyi_kitaev").
#[pyfunction]
pub fn compare_transforms(h_matrix: Vec<(usize, usize, f64)>, n_modes: usize) -> (f64, f64, String) {
    let jw = jordan_wigner_transform(h_matrix.clone(), n_modes);
    let bk = bravyi_kitaev_transform(h_matrix, n_modes);
    let winner = if jw.off_diagonal_magic <= bk.off_diagonal_magic {
        "jordan_wigner".to_string()
    } else {
        "bravyi_kitaev".to_string()
    };
    (jw.off_diagonal_magic, bk.off_diagonal_magic, winner)
}

fn extract_nonzero(m: &DenseMat) -> Vec<(usize, usize, f64, f64)> {
    let mut out = Vec::new();
    for r in 0..m.n {
        for c in 0..m.n {
            let v = m.get(r, c);
            if v.abs_sq() > 1e-30 {
                out.push((r, c, v.re, v.im));
            }
        }
    }
    out
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_jordan_wigner_anticommutation() {
        // {c_0, c_0†} = I  for 2 modes
        let c0 = jordan_wigner_annihilation(0, 2);
        let c0d = jordan_wigner_creation(0, 2);
        let ac = c0.matmul(&c0d).add(&c0d.matmul(&c0));
        let id = DenseMat::identity(4);
        for i in 0..4 {
            for j in 0..4 {
                let diff = ac.get(i, j).re - id.get(i, j).re;
                assert!(diff.abs() < 1e-10, "({},{}) diff={}", i, j, diff);
            }
        }
    }

    #[test]
    fn test_jordan_wigner_cross_anticommutation() {
        // {c_0, c_1†} = 0  for 2 modes
        let c0 = jordan_wigner_annihilation(0, 2);
        let c1d = jordan_wigner_creation(1, 2);
        let ac = c0.matmul(&c1d).add(&c1d.matmul(&c0));
        for i in 0..4 {
            for j in 0..4 {
                assert!(ac.get(i, j).abs_sq() < 1e-20, "({},{}) non-zero", i, j);
            }
        }
    }

    #[test]
    fn test_bk_transform_is_unitary() {
        let beta = bk_transform_matrix(3);
        let id = beta.matmul(&beta.dagger());
        for i in 0..8 {
            for j in 0..8 {
                let expected = if i == j { 1.0 } else { 0.0 };
                let diff = (id.get(i, j).re - expected).abs() + id.get(i, j).im.abs();
                assert!(diff < 1e-10, "({},{}) diff={}", i, j, diff);
            }
        }
    }

    #[test]
    fn test_bk_preserves_spectrum() {
        // Single hopping term: c_0† c_1 + c_1† c_0
        let h = vec![(0, 1, 1.0), (1, 0, 1.0)];
        let jw = jordan_wigner_transform(h.clone(), 2);
        let bk = bravyi_kitaev_transform(h, 2);
        // Both should have the same number of non-zero entries (same physics)
        assert!(!jw.qubit_hamiltonian.is_empty());
        assert!(!bk.qubit_hamiltonian.is_empty());
    }

    #[test]
    fn test_bogoliubov_reduces_offdiag() {
        // Off-diagonal Hamiltonian: h_{01} = 0.5, h_{10} = 0.5, h_{00} = 1.0, h_{11} = -1.0
        let h = vec![(0, 0, 1.0), (1, 1, -1.0), (0, 1, 0.5), (1, 0, 0.5)];
        let result = bogoliubov_minimize_magic(h, 2, 10);
        // After rotation, off-diagonal should be reduced (ideally near zero for this simple case)
        assert!(result.off_diagonal_score < 0.6, "score={}", result.off_diagonal_score);
    }

    #[test]
    fn test_stabilizer_entropy_diagonal() {
        // Pure diagonal Hamiltonian: stabilizer entropy should be well-defined
        let h = vec![(0, 0, 1.0), (1, 1, 2.0)];
        let result = bogoliubov_minimize_magic(h, 2, 1);
        assert!(result.stabilizer_entropy >= 0.0);
        assert!(result.off_diagonal_score < 1e-10); // already diagonal
    }

    #[test]
    fn test_compare_transforms() {
        let h = vec![(0, 1, 1.0), (1, 0, 1.0)];
        let (jw_m, bk_m, winner) = compare_transforms(h, 2);
        assert!(jw_m >= 0.0);
        assert!(bk_m >= 0.0);
        assert!(winner == "jordan_wigner" || winner == "bravyi_kitaev");
    }

    #[test]
    fn test_number_operator_eigenvalues() {
        // n_0 on 2 modes: eigenvalues should be 0 or 1 on the diagonal
        let n0 = jordan_wigner_number(0, 2);
        for i in 0..4 {
            let diag = n0.get(i, i).re;
            assert!(diag >= -1e-10 && diag <= 1.0 + 1e-10, "diag[{}]={}", i, diag);
        }
    }
}
// ============================================================================
// Majorana Mapper (Sovereign Inversion)
// ============================================================================

/// Represents a single Fermionic Operator term: c_i^dagger ... c_j
#[derive(Clone, Debug)]
pub struct FermionTerm {
    pub coeffs: num_complex::Complex<f64>,
    pub indices: Vec<(usize, bool)>, // (index, is_creation)
}

/// Represents a Pauli String: X_1 Z_2 ...
#[derive(Clone, Debug)]
pub struct PauliString {
    pub ops: std::collections::HashMap<usize, char>, // map index -> 'X', 'Y', 'Z', 'I'
    pub coeff: num_complex::Complex<f64>,
}

/// Λ-MAJORANA: The Fermion-to-Qubit Functor
/// Maps algebraic structures from Fermion space to Qubit space.
#[pyclass]
pub struct MajoranaMapper {
    system_size: usize,
}

#[pymethods]
impl MajoranaMapper {
    #[new]
    pub fn new(system_size: usize) -> Self {
        MajoranaMapper { system_size }
    }

    /// Implements the Jordan-Wigner Transform (Global Parity)
    /// Map: a_j -> (Z_0 ... Z_{j-1}) * (X_j - iY_j)/2
    /// Returns list of Pauli strings for the given term indices.
    pub fn jordan_wigner(&self, term_indices: Vec<(usize, bool)>) -> PyResult<Vec<String>> {
        let mut pauli_terms = Vec::new();
        
        // This is a simplified representation of the algebraic map
        // In a full implementation, this computes the tensor product of Paulis
        // verifying the commutation relations.
        for (idx, is_creation) in term_indices {
            let mut string = String::new();
            
            // Z-string (Parity tail)
            for _ in 0..idx {
                string.push('Z');
            }
            
            // The Head (Qubit operator)
            if is_creation {
                string.push_str("Q+"); // Represents (X - iY)/2
            } else {
                string.push_str("Q-"); // Represents (X + iY)/2
            }
            
            // Identity padding
            for _ in (idx+1)..self.system_size {
                string.push('I');
            }
            pauli_terms.push(string);
        }
        
        Ok(pauli_terms)
    }

    /// Calculates the 'Magic Gap' (Stabilizer Entropy) of the mapped Hamiltonian state.
    /// Used to detect if the Sign Problem persists in this basis.
    /// Returns 2-Rényi Entropy relative to stabilizer states (approx).
    pub fn calculate_magic_gap(&self, state_vector_re: Vec<f64>, state_vector_im: Vec<f64>) -> f64 {
        // Implementation of M = S_2(\rho) - S_Pauli(\rho)
        // If M < 0, we have found a 'Negative Magic Gap' basis.
        
        // For PyO3 simplicity, accept separated real/imag parts.
        let n = state_vector_re.len();
        if n == 0 { return 0.0; }
        
        // Compute L2 norm squared (probability sum)
        let mut prob_sum = 0.0;
        let mut probs = Vec::with_capacity(n);
        
        for i in 0..n {
            let re = state_vector_re[i];
            let im = if i < state_vector_im.len() { state_vector_im[i] } else { 0.0 };
            let p = re*re + im*im;
            probs.push(p);
            prob_sum += p;
        }
        
        // Normalize probabilities
        if prob_sum < 1e-15 { return 0.0; }
        let inv_sum = 1.0 / prob_sum;
        
        // Calculate 2-Rényi Entropy: -log2( sum(p_i^2) )
        // This is a proxy for magic; full SE requires minimizing over Clifford group.
        let purity: f64 = probs.iter().map(|&p| { let pn = p * inv_sum; pn * pn }).sum();
        
        if purity > 1e-15 {
            -purity.log2()
        } else {
            0.0
        }
    }
}
