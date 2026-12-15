// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__schrodinger_unitary.rs bytes=41978 sha256=de79845e2dbdc70c36eb1337944aa69a1e522f1cb97a672adc5077c6cd2c1a73
//! # L058 — Schrödinger Equation as Unitary Generator (Lambda 505)
//! status: Coal
//! compressed_from: direct placement — same operator family as quantum mechanics
//!
//! The Schrödinger equation iℏ d|ψ⟩/dt = H|ψ⟩ as the infinitesimal generator
//! of a one-parameter family of unitary natural transformations U(t) = e^{-iHt/ℏ}
//! on the Hilbert-space sheaf.
//!
//! ## Categorical Structure
//! - **Sheaf:** Hilbert space H over parameter space (time)
//! - **Fiber at t:** Space of quantum states |ψ(t)⟩
//! - **U(t):** One-parameter unitary group, natural transformation on sheaf
//! - **Generator:** H = iℏ dU/dt|_{t=0} (self-adjoint ⟺ Stone's theorem)
//! - **H¹ obstruction:** |‖ψ(t)‖/‖ψ(0)‖ - 1| = 0 iff unitary
//!
//! ## Key results:
//! - Self-adjoint H → unitary U(t), probability conserved (Stone's theorem)
//! - Non-Hermitian H → non-unitary evolution, H¹ > 0 (probability leakage)
//! - Group property: U(t₁)U(t₂) = U(t₁+t₂)
//! - Composition with Heisenberg picture: O(t) = U†(t)OU(t)
//!
//! Tower: down -> l058/quantum_mech (Ket, Pauli, Schrödinger step)
//!        across -> l058/noether_symmetry (conservation laws)
//!        up -> l059 (QFT), l066 (TQFT)

/// Step size for numerical derivative of U(t) to extract generator.
const H_TIME: f64 = 1e-7;

// ============================================================================
// Complex Matrix Arithmetic (self-contained, no nalgebra dependency)
// ============================================================================

/// Complex number (re, im).
type C = (f64, f64);

/// N×N complex matrix stored as Vec<Vec<C>>.
type CMat = Vec<Vec<C>>;

fn c_add(a: C, b: C) -> C {
    (a.0 + b.0, a.1 + b.1)
}
fn c_sub(a: C, b: C) -> C {
    (a.0 - b.0, a.1 - b.1)
}
fn c_mul(a: C, b: C) -> C {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
fn c_conj(a: C) -> C {
    (a.0, -a.1)
}
fn c_norm_sq(a: C) -> f64 {
    a.0 * a.0 + a.1 * a.1
}
fn c_scale(s: f64, a: C) -> C {
    (s * a.0, s * a.1)
}

/// Identity matrix I_n.
fn eye(n: usize) -> CMat {
    let mut m = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    m[i][i] = (1.0, 0.0);
                }
                None => break,
            }
        }
    }
    m
}

/// Matrix multiplication A * B.
fn mat_mul(a: &CMat, b: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut sum = (0.0, 0.0);
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                sum = c_add(sum, c_mul(a[i][k], b[k][j]));
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                c[i][j] = sum;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

/// Matrix addition A + B.
fn mat_add(a: &CMat, b: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                c[i][j] = c_add(a[i][j], b[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

/// Scalar * Matrix.
fn mat_scale(s: C, a: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                c[i][j] = c_mul(s, a[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

/// Hermitian conjugate A† (transpose + complex conjugate).
fn mat_adjoint(a: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                c[i][j] = c_conj(a[j][i]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

/// Matrix-vector multiplication A|ψ⟩.
fn mat_vec(a: &CMat, v: &[C]) -> Vec<C> {
    let n = a.len();
    let mut result = vec![(0.0, 0.0); n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut sum = (0.0, 0.0);
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    sum = c_add(sum, c_mul(a[i][j], v[j]));
                                }
                                None => break,
                            }
                        }
                    }
                    result[i] = sum;
                }
                None => break,
            }
        }
    }
    result
}

// ============================================================================
// Matrix Exponential via Padé Approximation
// ============================================================================

/// Matrix exponential e^A via scaling-and-squaring with Padé(6,6).
///
/// 1. Scale: find s such that ‖A/2^s‖ < 1
/// 2. Padé(6,6): e^X ≈ [D_6(X)]^{-1} N_6(X)
/// 3. Square: e^A = (e^{A/2^s})^{2^s}
pub fn matrix_exp(a: &CMat) -> CMat {
    let n = a.len();

    // 1. Compute Frobenius norm
    let mut norm = 0.0_f64;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                norm += c_norm_sq(a[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    norm = norm.sqrt();

    // 2. Scaling: s = max(0, ceil(log2(norm)))
    let s = if norm > 1.0 {
        (norm.log2().ceil() as u32).max(1)
    } else {
        0
    };
    let scale = 1.0 / (1u64 << s) as f64;
    let a_scaled = mat_scale((scale, 0.0), a);

    // 3. Padé(6,6) approximation
    // Coefficients: b_k = (2p - k)! * p! / ((2p)! * k! * (p-k)!)  for p=6
    let b: [f64; 7] = [
        1.0,
        0.5,
        1.0 / 9.0,
        1.0 / 72.0,
        1.0 / 1008.0,
        1.0 / 30240.0,
        1.0 / 1814400.0,
    ];

    // Compute powers of A_scaled
    let a2 = mat_mul(&a_scaled, &a_scaled);
    let a4 = mat_mul(&a2, &a2);
    let a6 = mat_mul(&a4, &a2);

    let id = eye(n);

    // N_6 = b[0]*I + b[1]*A + b[2]*A² + b[3]*A³ + b[4]*A⁴ + b[5]*A⁵ + b[6]*A⁶
    // D_6 = b[0]*I - b[1]*A + b[2]*A² - b[3]*A³ + b[4]*A⁴ - b[5]*A⁵ + b[6]*A⁶
    let a3 = mat_mul(&a2, &a_scaled);
    let a5 = mat_mul(&a4, &a_scaled);

    let mut n_mat = mat_scale((b[0], 0.0), &id);
    let mut d_mat = mat_scale((b[0], 0.0), &id);

    let powers = [&a_scaled, &a2, &a3, &a4, &a5, &a6];
    {
        let mut __iter = (powers.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((k, pow)) => {
                    let coeff = b[k + 1];
                    let term = mat_scale((coeff, 0.0), pow);
                    n_mat = mat_add(&n_mat, &term);
                    if (k + 1) % 2 == 1 {
                        // Odd powers: subtract for D
                        d_mat = mat_add(&d_mat, &mat_scale((-coeff, 0.0), pow));
                    } else {
                        d_mat = mat_add(&d_mat, &term);
                    }
                }
                None => break,
            }
        }
    }

    // e^A_scaled ≈ D^{-1} * N
    // For small matrices, use direct Gaussian elimination
    let result = solve_matrix_system(&d_mat, &n_mat);

    // 4. Squaring: e^A = (e^{A/2^s})^{2^s}
    let mut exp_a = result;
    {
        let mut __iter = (0..s).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    exp_a = mat_mul(&exp_a, &exp_a);
                }
                None => break,
            }
        }
    }
    exp_a
}

/// Solve D * X = N for X using Gaussian elimination with partial pivoting.
/// Returns X = D^{-1} * N.
fn solve_matrix_system(d: &CMat, n_rhs: &CMat) -> CMat {
    let dim = d.len();

    // Augmented matrix [D | N]
    let mut aug: Vec<Vec<C>> = vec![vec![(0.0, 0.0); 2 * dim]; dim];
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                aug[i][j] = d[i][j];
                                aug[i][dim + j] = n_rhs[i][j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Forward elimination with partial pivoting
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    // Find pivot
                    let mut max_norm = c_norm_sq(aug[col][col]);
                    let mut max_row = col;
                    {
                        let mut __iter = ((col + 1)..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let norm = c_norm_sq(aug[row][col]);
                                    if norm > max_norm {
                                        max_norm = norm;
                                        max_row = row;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    aug.swap(col, max_row);

                    let pivot = aug[col][col];
                    // Eliminate below
                    {
                        let mut __iter = ((col + 1)..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let factor = c_mul(aug[row][col], c_inv(pivot));
                                    aug[row][col] = (0.0, 0.0);
                                    {
                                        let mut __iter = ((col + 1)..(2 * dim)).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    let sub = c_mul(factor, aug[col][j]);
                                                    aug[row][j] = c_sub(aug[row][j], sub);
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

    // Back substitution
    {
        let mut __iter = ((0..dim).rev()).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let pivot = aug[col][col];
                    {
                        let mut __iter = (dim..(2 * dim)).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    aug[col][j] = c_mul(aug[col][j], c_inv(pivot));
                                }
                                None => break,
                            }
                        }
                    }
                    {
                        let mut __iter = (0..col).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let factor = aug[row][col];
                                    {
                                        let mut __iter = (dim..(2 * dim)).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    let sub = c_mul(factor, aug[col][j]);
                                                    aug[row][j] = c_sub(aug[row][j], sub);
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

    // Extract solution
    let mut x = vec![vec![(0.0, 0.0); dim]; dim];
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                x[i][j] = aug[i][dim + j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    x
}

/// Complex inverse: 1/z = z̄/|z|².
fn c_inv(z: C) -> C {
    let n = c_norm_sq(z);
    (z.0 / n, -z.1 / n)
}

// ============================================================================
// Unitary Time Evolution
// ============================================================================

/// Hamiltonian operator: N×N Hermitian matrix.
pub struct Hamiltonian {
    /// H[i][j] as complex (re, im). Must be Hermitian: H[i][j] = conj(H[j][i]).
    pub matrix: CMat,
}

impl Hamiltonian {
    /// Check if the matrix is Hermitian: H = H†.
    /// Returns the L¹ norm of H - H†.
    pub fn hermiticity_defect(&self) -> f64 {
        let n = self.matrix.len();
        let mut defect = 0.0;
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(self.matrix[i][j], c_conj(self.matrix[j][i]));
                                    defect += c_norm_sq(diff).sqrt();
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        defect
    }

    /// Dimension of the Hilbert space.
    pub fn dim(&self) -> usize {
        self.matrix.len()
    }
}

/// Compute the unitary time evolution operator U(t) = e^{-iHt/ℏ}.
///
/// This is the one-parameter unitary group generated by H.
/// Stone's theorem: H self-adjoint ⟺ U(t) is unitary for all t.
pub fn unitary_evolution(h: &Hamiltonian, t: f64, hbar: f64) -> CMat {
    let n = h.dim();
    // -iHt/ℏ: coefficient is -i * (t/ℏ)
    let coeff = (0.0, -t / hbar);

    let mut exponent = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                exponent[i][j] = c_mul(coeff, h.matrix[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    matrix_exp(&exponent)
}

/// Check unitarity of a matrix: U†U = I.
/// Returns the L¹ norm of U†U - I.
pub fn unitarity_defect(u: &CMat) -> f64 {
    let n = u.len();
    let u_dag = mat_adjoint(u);
    let product = mat_mul(&u_dag, u);
    let id = eye(n);

    let mut defect = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let diff = c_sub(product[i][j], id[i][j]);
                                defect += c_norm_sq(diff).sqrt();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    defect
}

/// Check the group property: U(t₁)U(t₂) = U(t₁+t₂).
/// Returns the L¹ norm of the discrepancy.
pub fn group_property_defect(h: &Hamiltonian, t1: f64, t2: f64, hbar: f64) -> f64 {
    let u1 = unitary_evolution(h, t1, hbar);
    let u2 = unitary_evolution(h, t2, hbar);
    let u12 = unitary_evolution(h, t1 + t2, hbar);

    let product = mat_mul(&u1, &u2);
    let n = h.dim();

    let mut defect = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let diff = c_sub(product[i][j], u12[i][j]);
                                defect += c_norm_sq(diff).sqrt();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    defect
}

/// Extract the infinitesimal generator from U(t) by numerical differentiation.
///
/// H_extracted = iℏ dU/dt|_{t=0} = iℏ (U(δt) - I) / δt
///
/// Should match the original Hamiltonian H.
pub fn extract_generator(h: &Hamiltonian, hbar: f64) -> CMat {
    let u_dt = unitary_evolution(h, H_TIME, hbar);
    let n = h.dim();
    let id = eye(n);

    // (U(dt) - I) / dt
    let mut du = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                du[i][j] = c_scale(1.0 / H_TIME, c_sub(u_dt[i][j], id[i][j]));
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    // H = iℏ * dU/dt
    let i_hbar = (0.0, hbar);
    mat_scale(i_hbar, &du)
}

// ============================================================================
// H¹ Obstruction: Unitarity Violation
// ============================================================================

/// Evolve a state vector |ψ⟩ under U(t) and measure norm change.
///
/// Returns |‖U(t)|ψ⟩‖/‖|ψ⟩‖ - 1|.
/// For unitary U: this is exactly 0.
/// For non-unitary (dissipative): this is > 0.
pub fn h1_norm_change(u: &CMat, psi: &[C]) -> f64 {
    let psi_evolved = mat_vec(u, psi);
    let norm_0: f64 = psi.iter().map(|c| c_norm_sq(*c)).sum::<f64>().sqrt();
    let norm_t: f64 = psi_evolved
        .iter()
        .map(|c| c_norm_sq(*c))
        .sum::<f64>()
        .sqrt();
    (norm_t / norm_0 - 1.0).abs()
}

/// H¹ obstruction for the full evolution: maximum norm change over sample states.
///
/// Tests unitarity over a basis of states.
pub fn h1_basis_max(u: &CMat) -> f64 {
    let n = u.len();
    let mut max_h1 = 0.0_f64;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let mut psi = vec![(0.0, 0.0); n];
                    psi[k] = (1.0, 0.0);
                    let h1 = h1_norm_change(u, &psi);
                    max_h1 = max_h1.max(h1);
                }
                None => break,
            }
        }
    }
    max_h1
}

// ============================================================================
// Verdict
// ============================================================================

/// Result of evaluating Schrödinger unitary generation.
#[derive(Debug, Clone)]
pub struct SchrodingerUnitaryVerdict {
    /// H¹ obstruction: max norm change over basis states.
    pub h1_obstruction: f64,
    /// Unitarity defect: ‖U†U - I‖.
    pub unitarity_defect: f64,
    /// Group property defect: ‖U(t₁)U(t₂) - U(t₁+t₂)‖.
    pub group_defect: f64,
    /// Generator recovery defect: ‖H_extracted - H‖.
    pub generator_defect: f64,
    /// Whether Hamiltonian is Hermitian.
    pub hermiticity_defect: f64,
    /// Overall: is this a valid unitary evolution?
    pub is_unitary: bool,
}

/// Full evaluation of the Schrödinger unitary generation for a Hamiltonian.
pub fn evaluate_schrodinger_unitary(
    h: &Hamiltonian,
    t: f64,
    hbar: f64,
    tolerance: f64,
) -> SchrodingerUnitaryVerdict {
    let u = unitary_evolution(h, t, hbar);

    // H¹: norm preservation
    let h1 = h1_basis_max(&u);

    // Unitarity: U†U = I
    let u_def = unitarity_defect(&u);

    // Group: U(t/2)U(t/2) = U(t)
    let g_def = group_property_defect(h, t / 2.0, t / 2.0, hbar);

    // Generator recovery: iℏ dU/dt|₀ = H
    let h_extracted = extract_generator(h, hbar);
    let n = h.dim();
    let mut gen_def = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let diff = c_sub(h_extracted[i][j], h.matrix[i][j]);
                                gen_def += c_norm_sq(diff).sqrt();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let herm_def = h.hermiticity_defect();

    SchrodingerUnitaryVerdict {
        h1_obstruction: h1,
        unitarity_defect: u_def,
        group_defect: g_def,
        generator_defect: gen_def,
        hermiticity_defect: herm_def,
        is_unitary: h1 < tolerance && u_def < tolerance,
    }
}

// ============================================================================
// Standard Hamiltonians
// ============================================================================

/// Pauli-Z Hamiltonian: H = ω σ_z (spin-½ in magnetic field).
pub fn spin_half_hamiltonian(omega: f64) -> Hamiltonian {
    Hamiltonian {
        matrix: vec![
            vec![(omega, 0.0), (0.0, 0.0)],
            vec![(0.0, 0.0), (-omega, 0.0)],
        ],
    }
}

/// Pauli-X Hamiltonian: H = ω σ_x (Rabi oscillation).
pub fn rabi_hamiltonian(omega: f64) -> Hamiltonian {
    Hamiltonian {
        matrix: vec![
            vec![(0.0, 0.0), (omega, 0.0)],
            vec![(omega, 0.0), (0.0, 0.0)],
        ],
    }
}

/// Harmonic oscillator Hamiltonian (truncated to n levels).
///
/// H = ℏω(a†a + ½) where (a†a)_{ij} = i δ_{ij}.
/// In the energy basis: H_{ii} = ℏω(i + ½).
pub fn harmonic_oscillator_hamiltonian(omega: f64, hbar: f64, n_levels: usize) -> Hamiltonian {
    let mut matrix = vec![vec![(0.0, 0.0); n_levels]; n_levels];
    {
        let mut __iter = (0..n_levels).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    matrix[i][i] = (hbar * omega * (i as f64 + 0.5), 0.0);
                }
                None => break,
            }
        }
    }
    Hamiltonian { matrix }
}

/// Dissipative (non-Hermitian) Hamiltonian: H = ω σ_z - iγ|1⟩⟨1|.
///
/// Models decay from excited state with rate γ.
/// NOT Hermitian → evolution is NOT unitary → H¹ > 0.
pub fn dissipative_hamiltonian(omega: f64, gamma: f64) -> Hamiltonian {
    Hamiltonian {
        matrix: vec![
            vec![(omega, 0.0), (0.0, 0.0)],
            vec![(0.0, 0.0), (-omega, -gamma)],
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    // ========================================================================
    // 1. Matrix exponential correctness
    // ========================================================================

    #[test]
    fn test_exp_zero_is_identity() {
        let zero = vec![vec![(0.0, 0.0); 3]; 3];
        let exp_zero = matrix_exp(&zero);
        let id = eye(3);
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..3).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(exp_zero[i][j], id[i][j]);
                                    assert!(
                                        c_norm_sq(diff).sqrt() < 1e-10,
                                        "e^0 should be I, got [{i}][{j}] = {:?}",
                                        exp_zero[i][j]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_exp_diagonal() {
        // e^{diag(a,b)} = diag(e^a, e^b)
        let a = 0.5;
        let b = -0.3;
        let m = vec![vec![(a, 0.0), (0.0, 0.0)], vec![(0.0, 0.0), (b, 0.0)]];
        let exp_m = matrix_exp(&m);
        assert!((exp_m[0][0].0 - a.exp()).abs() < 1e-8, "e^a wrong");
        assert!((exp_m[1][1].0 - b.exp()).abs() < 1e-8, "e^b wrong");
        assert!(c_norm_sq(exp_m[0][1]) < 1e-15, "off-diag should be 0");
        assert!(c_norm_sq(exp_m[1][0]) < 1e-15, "off-diag should be 0");
    }

    #[test]
    fn test_exp_imaginary_diagonal() {
        // e^{iθ} = cos θ + i sin θ
        let theta = PI / 3.0;
        let m = vec![vec![(0.0, theta)]];
        let exp_m = matrix_exp(&m);
        assert!((exp_m[0][0].0 - theta.cos()).abs() < 1e-8, "cos θ wrong");
        assert!((exp_m[0][0].1 - theta.sin()).abs() < 1e-8, "sin θ wrong");
    }

    // ========================================================================
    // 2. Spin-½ unitary evolution
    // ========================================================================

    #[test]
    fn test_spin_half_unitarity() {
        let h = spin_half_hamiltonian(1.0);
        let t = 1.5;
        let hbar = 1.0;
        let u = unitary_evolution(&h, t, hbar);
        let defect = unitarity_defect(&u);
        assert!(
            defect < 1e-8,
            "Spin-½ U(t) must be unitary, defect = {}",
            defect
        );
    }

    #[test]
    fn test_spin_half_h1_zero() {
        let h = spin_half_hamiltonian(1.0);
        let t = 2.0;
        let hbar = 1.0;
        let u = unitary_evolution(&h, t, hbar);
        let h1 = h1_basis_max(&u);
        assert!(h1 < 1e-8, "Hermitian H must give H¹ = 0, got {}", h1);
    }

    #[test]
    fn test_spin_half_group_property() {
        let h = spin_half_hamiltonian(1.5);
        let hbar = 1.0;
        let defect = group_property_defect(&h, 0.7, 0.3, hbar);
        assert!(
            defect < 1e-6,
            "U(t₁)U(t₂) must equal U(t₁+t₂), defect = {}",
            defect
        );
    }

    #[test]
    fn test_spin_half_generator_recovery() {
        let h = spin_half_hamiltonian(2.0);
        let hbar = 1.0;
        let h_extracted = extract_generator(&h, hbar);
        let n = h.dim();
        let mut defect = 0.0;
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(h_extracted[i][j], h.matrix[i][j]);
                                    defect += c_norm_sq(diff).sqrt();
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        assert!(
            defect < 1e-4,
            "Extracted generator must match H, defect = {}",
            defect
        );
    }

    #[test]
    fn test_spin_half_full_verdict() {
        let h = spin_half_hamiltonian(1.0);
        let verdict = evaluate_schrodinger_unitary(&h, 1.0, 1.0, 1e-6);
        assert!(
            verdict.is_unitary,
            "Spin-½ must be unitary, verdict = {:?}",
            verdict
        );
        assert!(verdict.hermiticity_defect < 1e-12, "σ_z must be Hermitian");
    }

    // ========================================================================
    // 3. Rabi oscillation
    // ========================================================================

    #[test]
    fn test_rabi_unitarity() {
        let h = rabi_hamiltonian(1.0);
        let u = unitary_evolution(&h, 1.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(
            defect < 1e-8,
            "Rabi H must give unitary U, defect = {}",
            defect
        );
    }

    #[test]
    fn test_rabi_spin_flip() {
        // U(t = π/(2ω)) with H = ω σ_x flips |0⟩ → -i|1⟩
        let omega = 1.0;
        let hbar = 1.0;
        let h = rabi_hamiltonian(omega);
        let t = PI / (2.0 * omega);
        let u = unitary_evolution(&h, t, hbar);

        // Apply to |0⟩
        let psi_0 = vec![(1.0, 0.0), (0.0, 0.0)];
        let psi_t = mat_vec(&u, &psi_0);

        // Should be |1⟩ (up to phase): |⟨1|ψ(t)⟩|² ≈ 1
        let prob_1 = c_norm_sq(psi_t[1]);
        assert!(
            (prob_1 - 1.0).abs() < 1e-6,
            "Rabi π-pulse should flip |0⟩ → |1⟩, P(1) = {}",
            prob_1
        );
    }

    // ========================================================================
    // 4. Harmonic oscillator
    // ========================================================================

    #[test]
    fn test_harmonic_oscillator_unitarity() {
        let n_levels = 5;
        let h = harmonic_oscillator_hamiltonian(1.0, 1.0, n_levels);
        let u = unitary_evolution(&h, 2.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(defect < 1e-7, "HO must give unitary U, defect = {}", defect);
    }

    #[test]
    fn test_harmonic_oscillator_energy_levels() {
        // E_n = ℏω(n + ½)
        let omega = 2.0;
        let hbar = 1.0;
        let n_levels = 4;
        let h = harmonic_oscillator_hamiltonian(omega, hbar, n_levels);

        {
            let mut __iter = (0..n_levels).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let expected = hbar * omega * (n as f64 + 0.5);
                        assert!(
                            (h.matrix[n][n].0 - expected).abs() < 1e-12,
                            "E_{} = {}, expected {}",
                            n,
                            h.matrix[n][n].0,
                            expected
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_harmonic_oscillator_periodicity() {
        // U(T) = e^{-iπ} I = -I for period T = 2π/ω (up to phase)
        // Actually U(T)|n⟩ = e^{-iE_n T/ℏ}|n⟩ = e^{-i2π(n+½)}|n⟩ = e^{-iπ}|n⟩ = -|n⟩
        let omega = 1.0;
        let hbar = 1.0;
        let n_levels = 3;
        let h = harmonic_oscillator_hamiltonian(omega, hbar, n_levels);
        let period = 2.0 * PI / omega;
        let u = unitary_evolution(&h, period, hbar);

        // U(T) should be -I (global phase e^{-iπ} = -1)
        {
            let mut __iter = (0..n_levels).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n_levels).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let expected = if i == j { (-1.0, 0.0) } else { (0.0, 0.0) };
                                    let diff = c_sub(u[i][j], expected);
                                    assert!(
                                        c_norm_sq(diff).sqrt() < 1e-5,
                                        "U(T)[{i}][{j}] = {:?}, expected {:?}",
                                        u[i][j],
                                        expected
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    // ========================================================================
    // 5. Dissipative (non-Hermitian) → H¹ > 0
    // ========================================================================

    #[test]
    fn test_dissipative_not_hermitian() {
        let h = dissipative_hamiltonian(1.0, 0.5);
        let defect = h.hermiticity_defect();
        assert!(
            defect > 0.1,
            "Dissipative H must not be Hermitian, defect = {}",
            defect
        );
    }

    #[test]
    fn test_dissipative_not_unitary() {
        let h = dissipative_hamiltonian(1.0, 0.5);
        let u = unitary_evolution(&h, 1.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(
            defect > 0.01,
            "Dissipative evolution must not be unitary, defect = {}",
            defect
        );
    }

    #[test]
    fn test_dissipative_h1_positive() {
        let h = dissipative_hamiltonian(1.0, 0.5);
        let u = unitary_evolution(&h, 1.0, 1.0);
        let h1 = h1_basis_max(&u);
        assert!(h1 > 0.01, "Dissipative H must have H¹ > 0, got {}", h1);
    }

    #[test]
    fn test_dissipative_verdict_not_unitary() {
        let h = dissipative_hamiltonian(1.0, 0.3);
        let verdict = evaluate_schrodinger_unitary(&h, 1.0, 1.0, 1e-6);
        assert!(
            !verdict.is_unitary,
            "Dissipative H must fail unitarity check, verdict = {:?}",
            verdict
        );
    }

    // ========================================================================
    // 6. Stone's theorem correspondence
    // ========================================================================

    #[test]
    fn test_stones_theorem_hermitian_implies_unitary() {
        // Hermitian H → unitary U(t) for all t
        let h = spin_half_hamiltonian(3.0);
        assert!(h.hermiticity_defect() < 1e-12, "H must be Hermitian");

        {
            let mut __iter = (&[0.1, 0.5, 1.0, 2.0, 5.0]).into_iter();
            loop {
                match __iter.next() {
                    Some(&t) => {
                        let u = unitary_evolution(&h, t, 1.0);
                        let defect = unitarity_defect(&u);
                        assert!(
                            defect < 1e-7,
                            "Hermitian H must give unitary U(t={t}), defect = {defect}"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_stones_theorem_non_hermitian_breaks_unitarity() {
        // Non-Hermitian H → non-unitary U(t)
        let h = dissipative_hamiltonian(1.0, 1.0);
        assert!(h.hermiticity_defect() > 0.1, "H must not be Hermitian");

        let u = unitary_evolution(&h, 1.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(
            defect > 0.01,
            "Non-Hermitian H must break unitarity, defect = {defect}"
        );
    }

    // ========================================================================
    // 7. Matrix arithmetic sanity
    // ========================================================================

    #[test]
    fn test_adjoint_hermitian() {
        // A Hermitian matrix equals its adjoint
        let m = vec![vec![(1.0, 0.0), (0.0, 1.0)], vec![(0.0, -1.0), (2.0, 0.0)]];
        let adj = mat_adjoint(&m);
        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(m[i][j], adj[i][j]);
                                    assert!(
                                        c_norm_sq(diff).sqrt() < 1e-12,
                                        "Hermitian matrix should equal its adjoint"
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__schrodinger_unitary.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__schrodinger_unitary.rs bytes=33497 sha256=5de2c816ddffe17998f36323c5ab9b54ce050f9c0e9485704d841b22fc9f68bc

const H_TIME: f64 = 1e-7;

type C = (f64, f64);

type CMat = Vec<Vec<C>>;

fn c_add(a: C, b: C) -> C {
    (a.0 + b.0, a.1 + b.1)
}
fn c_sub(a: C, b: C) -> C {
    (a.0 - b.0, a.1 - b.1)
}
fn c_mul(a: C, b: C) -> C {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
fn c_conj(a: C) -> C {
    (a.0, -a.1)
}
fn c_norm_sq(a: C) -> f64 {
    a.0 * a.0 + a.1 * a.1
}
fn c_scale(s: f64, a: C) -> C {
    (s * a.0, s * a.1)
}

fn eye(n: usize) -> CMat {
    let mut m = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    m[i][i] = (1.0, 0.0);
                }
                None => break,
            }
        }
    }
    m
}

fn mat_mul(a: &CMat, b: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut sum = (0.0, 0.0);
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                sum = c_add(sum, c_mul(a[i][k], b[k][j]));
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                c[i][j] = sum;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

fn mat_add(a: &CMat, b: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                c[i][j] = c_add(a[i][j], b[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

fn mat_scale(s: C, a: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                c[i][j] = c_mul(s, a[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

fn mat_adjoint(a: &CMat) -> CMat {
    let n = a.len();
    let mut c = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                c[i][j] = c_conj(a[j][i]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    c
}

fn mat_vec(a: &CMat, v: &[C]) -> Vec<C> {
    let n = a.len();
    let mut result = vec![(0.0, 0.0); n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut sum = (0.0, 0.0);
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    sum = c_add(sum, c_mul(a[i][j], v[j]));
                                }
                                None => break,
                            }
                        }
                    }
                    result[i] = sum;
                }
                None => break,
            }
        }
    }
    result
}

pub fn matrix_exp(a: &CMat) -> CMat {
    let n = a.len();

    let mut norm = 0.0_f64;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                norm += c_norm_sq(a[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    norm = norm.sqrt();

    let s = if norm > 1.0 {
        (norm.log2().ceil() as u32).max(1)
    } else {
        0
    };
    let scale = 1.0 / (1u64 << s) as f64;
    let a_scaled = mat_scale((scale, 0.0), a);

    let b: [f64; 7] = [
        1.0,
        0.5,
        1.0 / 9.0,
        1.0 / 72.0,
        1.0 / 1008.0,
        1.0 / 30240.0,
        1.0 / 1814400.0,
    ];

    let a2 = mat_mul(&a_scaled, &a_scaled);
    let a4 = mat_mul(&a2, &a2);
    let a6 = mat_mul(&a4, &a2);

    let id = eye(n);

    let a3 = mat_mul(&a2, &a_scaled);
    let a5 = mat_mul(&a4, &a_scaled);

    let mut n_mat = mat_scale((b[0], 0.0), &id);
    let mut d_mat = mat_scale((b[0], 0.0), &id);

    let powers = [&a_scaled, &a2, &a3, &a4, &a5, &a6];
    {
        let mut __iter = (powers.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((k, pow)) => {
                    let coeff = b[k + 1];
                    let term = mat_scale((coeff, 0.0), pow);
                    n_mat = mat_add(&n_mat, &term);
                    if (k + 1) % 2 == 1 {
                        d_mat = mat_add(&d_mat, &mat_scale((-coeff, 0.0), pow));
                    } else {
                        d_mat = mat_add(&d_mat, &term);
                    }
                }
                None => break,
            }
        }
    }

    let result = solve_matrix_system(&d_mat, &n_mat);

    let mut exp_a = result;
    {
        let mut __iter = (0..s).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    exp_a = mat_mul(&exp_a, &exp_a);
                }
                None => break,
            }
        }
    }
    exp_a
}

fn solve_matrix_system(d: &CMat, n_rhs: &CMat) -> CMat {
    let dim = d.len();

    let mut aug: Vec<Vec<C>> = vec![vec![(0.0, 0.0); 2 * dim]; dim];
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                aug[i][j] = d[i][j];
                                aug[i][dim + j] = n_rhs[i][j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let mut max_norm = c_norm_sq(aug[col][col]);
                    let mut max_row = col;
                    {
                        let mut __iter = ((col + 1)..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let norm = c_norm_sq(aug[row][col]);
                                    if norm > max_norm {
                                        max_norm = norm;
                                        max_row = row;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    aug.swap(col, max_row);

                    let pivot = aug[col][col];
                    {
                        let mut __iter = ((col + 1)..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let factor = c_mul(aug[row][col], c_inv(pivot));
                                    aug[row][col] = (0.0, 0.0);
                                    {
                                        let mut __iter = ((col + 1)..(2 * dim)).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    let sub = c_mul(factor, aug[col][j]);
                                                    aug[row][j] = c_sub(aug[row][j], sub);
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

    {
        let mut __iter = ((0..dim).rev()).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let pivot = aug[col][col];
                    {
                        let mut __iter = (dim..(2 * dim)).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    aug[col][j] = c_mul(aug[col][j], c_inv(pivot));
                                }
                                None => break,
                            }
                        }
                    }
                    {
                        let mut __iter = (0..col).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    let factor = aug[row][col];
                                    {
                                        let mut __iter = (dim..(2 * dim)).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    let sub = c_mul(factor, aug[col][j]);
                                                    aug[row][j] = c_sub(aug[row][j], sub);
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

    let mut x = vec![vec![(0.0, 0.0); dim]; dim];
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..dim).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                x[i][j] = aug[i][dim + j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    x
}

fn c_inv(z: C) -> C {
    let n = c_norm_sq(z);
    (z.0 / n, -z.1 / n)
}

pub struct Hamiltonian {
    pub matrix: CMat,
}

impl Hamiltonian {
    pub fn hermiticity_defect(&self) -> f64 {
        let n = self.matrix.len();
        let mut defect = 0.0;
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(self.matrix[i][j], c_conj(self.matrix[j][i]));
                                    defect += c_norm_sq(diff).sqrt();
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        defect
    }

    pub fn dim(&self) -> usize {
        self.matrix.len()
    }
}

pub fn unitary_evolution(h: &Hamiltonian, t: f64, hbar: f64) -> CMat {
    let n = h.dim();
    let coeff = (0.0, -t / hbar);

    let mut exponent = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                exponent[i][j] = c_mul(coeff, h.matrix[i][j]);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    matrix_exp(&exponent)
}

pub fn unitarity_defect(u: &CMat) -> f64 {
    let n = u.len();
    let u_dag = mat_adjoint(u);
    let product = mat_mul(&u_dag, u);
    let id = eye(n);

    let mut defect = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let diff = c_sub(product[i][j], id[i][j]);
                                defect += c_norm_sq(diff).sqrt();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    defect
}

pub fn group_property_defect(h: &Hamiltonian, t1: f64, t2: f64, hbar: f64) -> f64 {
    let u1 = unitary_evolution(h, t1, hbar);
    let u2 = unitary_evolution(h, t2, hbar);
    let u12 = unitary_evolution(h, t1 + t2, hbar);

    let product = mat_mul(&u1, &u2);
    let n = h.dim();

    let mut defect = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let diff = c_sub(product[i][j], u12[i][j]);
                                defect += c_norm_sq(diff).sqrt();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    defect
}

pub fn extract_generator(h: &Hamiltonian, hbar: f64) -> CMat {
    let u_dt = unitary_evolution(h, H_TIME, hbar);
    let n = h.dim();
    let id = eye(n);

    let mut du = vec![vec![(0.0, 0.0); n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                du[i][j] = c_scale(1.0 / H_TIME, c_sub(u_dt[i][j], id[i][j]));
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let i_hbar = (0.0, hbar);
    mat_scale(i_hbar, &du)
}

pub fn h1_norm_change(u: &CMat, psi: &[C]) -> f64 {
    let psi_evolved = mat_vec(u, psi);
    let norm_0: f64 = psi.iter().map(|c| c_norm_sq(*c)).sum::<f64>().sqrt();
    let norm_t: f64 = psi_evolved
        .iter()
        .map(|c| c_norm_sq(*c))
        .sum::<f64>()
        .sqrt();
    (norm_t / norm_0 - 1.0).abs()
}

pub fn h1_basis_max(u: &CMat) -> f64 {
    let n = u.len();
    let mut max_h1 = 0.0_f64;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let mut psi = vec![(0.0, 0.0); n];
                    psi[k] = (1.0, 0.0);
                    let h1 = h1_norm_change(u, &psi);
                    max_h1 = max_h1.max(h1);
                }
                None => break,
            }
        }
    }
    max_h1
}

#[derive(Debug, Clone)]
pub struct SchrodingerUnitaryVerdict {
    pub h1_obstruction: f64,
    pub unitarity_defect: f64,
    pub group_defect: f64,
    pub generator_defect: f64,
    pub hermiticity_defect: f64,
    pub is_unitary: bool,
}

pub fn evaluate_schrodinger_unitary(
    h: &Hamiltonian,
    t: f64,
    hbar: f64,
    tolerance: f64,
) -> SchrodingerUnitaryVerdict {
    let u = unitary_evolution(h, t, hbar);

    let h1 = h1_basis_max(&u);

    let u_def = unitarity_defect(&u);

    let g_def = group_property_defect(h, t / 2.0, t / 2.0, hbar);

    let h_extracted = extract_generator(h, hbar);
    let n = h.dim();
    let mut gen_def = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let diff = c_sub(h_extracted[i][j], h.matrix[i][j]);
                                gen_def += c_norm_sq(diff).sqrt();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let herm_def = h.hermiticity_defect();

    SchrodingerUnitaryVerdict {
        h1_obstruction: h1,
        unitarity_defect: u_def,
        group_defect: g_def,
        generator_defect: gen_def,
        hermiticity_defect: herm_def,
        is_unitary: h1 < tolerance && u_def < tolerance,
    }
}

pub fn spin_half_hamiltonian(omega: f64) -> Hamiltonian {
    Hamiltonian {
        matrix: vec![
            vec![(omega, 0.0), (0.0, 0.0)],
            vec![(0.0, 0.0), (-omega, 0.0)],
        ],
    }
}

pub fn rabi_hamiltonian(omega: f64) -> Hamiltonian {
    Hamiltonian {
        matrix: vec![
            vec![(0.0, 0.0), (omega, 0.0)],
            vec![(omega, 0.0), (0.0, 0.0)],
        ],
    }
}

pub fn harmonic_oscillator_hamiltonian(omega: f64, hbar: f64, n_levels: usize) -> Hamiltonian {
    let mut matrix = vec![vec![(0.0, 0.0); n_levels]; n_levels];
    {
        let mut __iter = (0..n_levels).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    matrix[i][i] = (hbar * omega * (i as f64 + 0.5), 0.0);
                }
                None => break,
            }
        }
    }
    Hamiltonian { matrix }
}

pub fn dissipative_hamiltonian(omega: f64, gamma: f64) -> Hamiltonian {
    Hamiltonian {
        matrix: vec![
            vec![(omega, 0.0), (0.0, 0.0)],
            vec![(0.0, 0.0), (-omega, -gamma)],
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn test_exp_zero_is_identity() {
        let zero = vec![vec![(0.0, 0.0); 3]; 3];
        let exp_zero = matrix_exp(&zero);
        let id = eye(3);
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..3).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(exp_zero[i][j], id[i][j]);
                                    assert!(
                                        c_norm_sq(diff).sqrt() < 1e-10,
                                        "e^0 should be I, got [{i}][{j}] = {:?}",
                                        exp_zero[i][j]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_exp_diagonal() {
        let a = 0.5;
        let b = -0.3;
        let m = vec![vec![(a, 0.0), (0.0, 0.0)], vec![(0.0, 0.0), (b, 0.0)]];
        let exp_m = matrix_exp(&m);
        assert!((exp_m[0][0].0 - a.exp()).abs() < 1e-8, "e^a wrong");
        assert!((exp_m[1][1].0 - b.exp()).abs() < 1e-8, "e^b wrong");
        assert!(c_norm_sq(exp_m[0][1]) < 1e-15, "off-diag should be 0");
        assert!(c_norm_sq(exp_m[1][0]) < 1e-15, "off-diag should be 0");
    }

    #[test]
    fn test_exp_imaginary_diagonal() {
        let theta = PI / 3.0;
        let m = vec![vec![(0.0, theta)]];
        let exp_m = matrix_exp(&m);
        assert!((exp_m[0][0].0 - theta.cos()).abs() < 1e-8, "cos θ wrong");
        assert!((exp_m[0][0].1 - theta.sin()).abs() < 1e-8, "sin θ wrong");
    }

    #[test]
    fn test_spin_half_unitarity() {
        let h = spin_half_hamiltonian(1.0);
        let t = 1.5;
        let hbar = 1.0;
        let u = unitary_evolution(&h, t, hbar);
        let defect = unitarity_defect(&u);
        assert!(
            defect < 1e-8,
            "Spin-½ U(t) must be unitary, defect = {}",
            defect
        );
    }

    #[test]
    fn test_spin_half_h1_zero() {
        let h = spin_half_hamiltonian(1.0);
        let t = 2.0;
        let hbar = 1.0;
        let u = unitary_evolution(&h, t, hbar);
        let h1 = h1_basis_max(&u);
        assert!(h1 < 1e-8, "Hermitian H must give H¹ = 0, got {}", h1);
    }

    #[test]
    fn test_spin_half_group_property() {
        let h = spin_half_hamiltonian(1.5);
        let hbar = 1.0;
        let defect = group_property_defect(&h, 0.7, 0.3, hbar);
        assert!(
            defect < 1e-6,
            "U(t₁)U(t₂) must equal U(t₁+t₂), defect = {}",
            defect
        );
    }

    #[test]
    fn test_spin_half_generator_recovery() {
        let h = spin_half_hamiltonian(2.0);
        let hbar = 1.0;
        let h_extracted = extract_generator(&h, hbar);
        let n = h.dim();
        let mut defect = 0.0;
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(h_extracted[i][j], h.matrix[i][j]);
                                    defect += c_norm_sq(diff).sqrt();
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        assert!(
            defect < 1e-4,
            "Extracted generator must match H, defect = {}",
            defect
        );
    }

    #[test]
    fn test_spin_half_full_verdict() {
        let h = spin_half_hamiltonian(1.0);
        let verdict = evaluate_schrodinger_unitary(&h, 1.0, 1.0, 1e-6);
        assert!(
            verdict.is_unitary,
            "Spin-½ must be unitary, verdict = {:?}",
            verdict
        );
        assert!(verdict.hermiticity_defect < 1e-12, "σ_z must be Hermitian");
    }

    #[test]
    fn test_rabi_unitarity() {
        let h = rabi_hamiltonian(1.0);
        let u = unitary_evolution(&h, 1.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(
            defect < 1e-8,
            "Rabi H must give unitary U, defect = {}",
            defect
        );
    }

    #[test]
    fn test_rabi_spin_flip() {
        let omega = 1.0;
        let hbar = 1.0;
        let h = rabi_hamiltonian(omega);
        let t = PI / (2.0 * omega);
        let u = unitary_evolution(&h, t, hbar);

        let psi_0 = vec![(1.0, 0.0), (0.0, 0.0)];
        let psi_t = mat_vec(&u, &psi_0);

        let prob_1 = c_norm_sq(psi_t[1]);
        assert!(
            (prob_1 - 1.0).abs() < 1e-6,
            "Rabi π-pulse should flip |0⟩ → |1⟩, P(1) = {}",
            prob_1
        );
    }

    #[test]
    fn test_harmonic_oscillator_unitarity() {
        let n_levels = 5;
        let h = harmonic_oscillator_hamiltonian(1.0, 1.0, n_levels);
        let u = unitary_evolution(&h, 2.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(defect < 1e-7, "HO must give unitary U, defect = {}", defect);
    }

    #[test]
    fn test_harmonic_oscillator_energy_levels() {
        let omega = 2.0;
        let hbar = 1.0;
        let n_levels = 4;
        let h = harmonic_oscillator_hamiltonian(omega, hbar, n_levels);

        {
            let mut __iter = (0..n_levels).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let expected = hbar * omega * (n as f64 + 0.5);
                        assert!(
                            (h.matrix[n][n].0 - expected).abs() < 1e-12,
                            "E_{} = {}, expected {}",
                            n,
                            h.matrix[n][n].0,
                            expected
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_harmonic_oscillator_periodicity() {
        let omega = 1.0;
        let hbar = 1.0;
        let n_levels = 3;
        let h = harmonic_oscillator_hamiltonian(omega, hbar, n_levels);
        let period = 2.0 * PI / omega;
        let u = unitary_evolution(&h, period, hbar);

        {
            let mut __iter = (0..n_levels).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n_levels).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let expected = if i == j { (-1.0, 0.0) } else { (0.0, 0.0) };
                                    let diff = c_sub(u[i][j], expected);
                                    assert!(
                                        c_norm_sq(diff).sqrt() < 1e-5,
                                        "U(T)[{i}][{j}] = {:?}, expected {:?}",
                                        u[i][j],
                                        expected
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_dissipative_not_hermitian() {
        let h = dissipative_hamiltonian(1.0, 0.5);
        let defect = h.hermiticity_defect();
        assert!(
            defect > 0.1,
            "Dissipative H must not be Hermitian, defect = {}",
            defect
        );
    }

    #[test]
    fn test_dissipative_not_unitary() {
        let h = dissipative_hamiltonian(1.0, 0.5);
        let u = unitary_evolution(&h, 1.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(
            defect > 0.01,
            "Dissipative evolution must not be unitary, defect = {}",
            defect
        );
    }

    #[test]
    fn test_dissipative_h1_positive() {
        let h = dissipative_hamiltonian(1.0, 0.5);
        let u = unitary_evolution(&h, 1.0, 1.0);
        let h1 = h1_basis_max(&u);
        assert!(h1 > 0.01, "Dissipative H must have H¹ > 0, got {}", h1);
    }

    #[test]
    fn test_dissipative_verdict_not_unitary() {
        let h = dissipative_hamiltonian(1.0, 0.3);
        let verdict = evaluate_schrodinger_unitary(&h, 1.0, 1.0, 1e-6);
        assert!(
            !verdict.is_unitary,
            "Dissipative H must fail unitarity check, verdict = {:?}",
            verdict
        );
    }

    #[test]
    fn test_stones_theorem_hermitian_implies_unitary() {
        let h = spin_half_hamiltonian(3.0);
        assert!(h.hermiticity_defect() < 1e-12, "H must be Hermitian");

        {
            let mut __iter = (&[0.1, 0.5, 1.0, 2.0, 5.0]).into_iter();
            loop {
                match __iter.next() {
                    Some(&t) => {
                        let u = unitary_evolution(&h, t, 1.0);
                        let defect = unitarity_defect(&u);
                        assert!(
                            defect < 1e-7,
                            "Hermitian H must give unitary U(t={t}), defect = {defect}"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_stones_theorem_non_hermitian_breaks_unitarity() {
        let h = dissipative_hamiltonian(1.0, 1.0);
        assert!(h.hermiticity_defect() > 0.1, "H must not be Hermitian");

        let u = unitary_evolution(&h, 1.0, 1.0);
        let defect = unitarity_defect(&u);
        assert!(
            defect > 0.01,
            "Non-Hermitian H must break unitarity, defect = {defect}"
        );
    }

    #[test]
    fn test_adjoint_hermitian() {
        let m = vec![vec![(1.0, 0.0), (0.0, 1.0)], vec![(0.0, -1.0), (2.0, 0.0)]];
        let adj = mat_adjoint(&m);
        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let diff = c_sub(m[i][j], adj[i][j]);
                                    assert!(
                                        c_norm_sq(diff).sqrt() < 1e-12,
                                        "Hermitian matrix should equal its adjoint"
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__schrodinger_unitary.rs
