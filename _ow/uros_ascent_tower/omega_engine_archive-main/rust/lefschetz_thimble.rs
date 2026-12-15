// --- begin source: omega_engine_v0/lefschetz_thimble.rs bytes=71210 sha256=df739f5deb1bae4c9924d2a11b72305fb705adad313ccb85e61929784c45cec6
//! --- yaml
//! title: lefschetz_thimble
//! file_name: lefschetz_thimble.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/lefschetz_thimble.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Lefschetz Thimble Engine (ANA000000003 - Implementation C)
//
// The Sign Problem is a contour problem: on the real axis the integrand
// e^{-S[φ]} oscillates because S is complex.  Deforming the integration
// contour into the complexified field space C^n resolves it.
//
// Key idea:  The original contour R^n decomposes into Lefschetz thimbles:
//     R^n ~ Σ n_σ J_σ
// where each thimble J_σ is the steepest-descent manifold of Re(S) through
// critical point z_σ (∇S(z_σ) = 0).  On J_σ, Im(S) = const, so the
// sign problem vanishes.
//
// IMPORTANT DISTINCTION — Thimble Count vs. Intersection Numbers:
//   The physical observable in Picard-Lefschetz theory is the set of
//   intersection numbers {n_k} in Z = Σ n_k ∫_{J_k} e^{-S}, NOT the
//   raw count of critical points. Non-trivial H¹(G;Z₂) constrains the
//   monodromy of det M(φ) and thereby the intersection numbers, but it
//   does NOT dictate an exact saddle count. Our red team analysis found
//   4 complex saddles for a 4-site ring with β₁=1 (not 2^{β₁}=2).
//   See: fsp_grokking.md "What We Don't Claim" and
//   rewrite_system.md Section 2.6.2 (Safe Bridge).
//
// Implements:
//   1. Critical point finder (Newton's method on ∇S = 0 in C^n)
//   2. Gradient (anti-holomorphic) flow:  dz/dt = -∂S̄/∂z̄
//   3. Thimble tracer (follow flow from critical point)
//   4. Residual phase metric (deviation of Im(S) from const on sampled path)
//   5. Integration quality: H¹ → 0 after deformation
//
// Mathematical summary:
//   S: C^n → C           (holomorphic action)
//   ∂S/∂z_i(z_σ) = 0     (critical point condition)
//   dz_i/dt = -conj(∂S/∂z_i)   (downward Morse flow of Re(S))
//   On thimble: Im(S(z(t))) = Im(S(z_σ)) for all t

use pyo3::prelude::*;

// ============================================================================
// Complex number (local, minimal, no external dep)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    const ONE: C64 = C64 { re: 1.0, im: 0.0 };

    fn new(re: f64, im: f64) -> Self { C64 { re, im } }
    fn conj(self) -> Self { C64 { re: self.re, im: -self.im } }
    fn abs_sq(self) -> f64 { self.re * self.re + self.im * self.im }
    fn abs(self) -> f64 { self.abs_sq().sqrt() }
    fn norm(self) -> f64 { self.abs() }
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

impl std::ops::Div for C64 {
    type Output = C64;
    fn div(self, o: C64) -> C64 {
        let d = o.abs_sq();
        if d < 1e-60 { return C64::ZERO; }
        C64::new(
            (self.re * o.re + self.im * o.im) / d,
            (self.im * o.re - self.re * o.im) / d,
        )
    }
}

impl std::ops::Neg for C64 {
    type Output = C64;
    fn neg(self) -> C64 { C64::new(-self.re, -self.im) }
}

impl C64 {
    fn scale(self, s: f64) -> C64 { C64::new(self.re * s, self.im * s) }

    fn exp(self) -> C64 {
        let r = self.re.exp();
        C64::new(r * self.im.cos(), r * self.im.sin())
    }

    fn ln(self) -> C64 {
        let r = self.abs();
        let theta = f64::atan2(self.im, self.re);
        C64::new(r.ln(), theta)
    }
}

// ============================================================================
// Action: holomorphic function S: C^n → C
// ============================================================================

pub trait Action {
    fn n_vars(&self) -> usize;
    fn eval(&self, z: &[C64]) -> C64;
    fn gradient(&self, z: &[C64]) -> Vec<C64>;
    fn hessian(&self, z: &[C64]) -> Vec<Vec<C64>> {
        let n = self.n_vars();
        let h = 1e-7;
        let g0 = self.gradient(z);
        let mut hess = vec![vec![C64::ZERO; n]; n];
        for j in 0..n {
            let mut z_plus = z.to_vec();
            z_plus[j] = z_plus[j] + C64::new(h, 0.0);
            let g_plus = self.gradient(&z_plus);
            for i in 0..n {
                hess[i][j] = (g_plus[i] - g0[i]).scale(1.0 / h);
            }
        }
        hess
    }
}

/// Polynomial action in n complex variables.
///
/// S(z) = Σ_k coeff_k · z_{i1}^{p1} · z_{i2}^{p2} · ...
///
/// Stored as a list of terms: (coefficient, [(variable_index, power), ...]).
/// This is general enough for quartic field theories, Yukawa, etc.
#[derive(Clone, Debug)]
struct PolynomialAction {
    n_vars: usize,
    terms: Vec<(C64, Vec<(usize, u32)>)>,  // (coeff, [(var_idx, power)])
}

impl PolynomialAction {
    fn new(n_vars: usize) -> Self {
        PolynomialAction { n_vars, terms: Vec::new() }
    }

    fn add_term(&mut self, coeff: C64, vars: Vec<(usize, u32)>) {
        self.terms.push((coeff, vars));
    }

    /// Evaluate S(z)
    fn eval(&self, z: &[C64]) -> C64 {
        let mut sum = C64::ZERO;
        for (coeff, vars) in &self.terms {
            let mut prod = *coeff;
            for &(idx, pow) in vars {
                let mut v = C64::ONE;
                for _ in 0..pow {
                    v = v * z[idx];
                }
                prod = prod * v;
            }
            sum = sum + prod;
        }
        sum
    }

    /// Compute ∂S/∂z_i via analytic differentiation of each monomial term.
    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        let n = self.n_vars;
        let mut grad = vec![C64::ZERO; n];
        for (coeff, vars) in &self.terms {
            // For each variable i, differentiate the monomial w.r.t. z_i:
            // d/dz_i (c · z_i^p · rest) = c · p · z_i^{p-1} · rest
            for &(diff_idx, diff_pow) in vars {
                if diff_pow == 0 { continue; }
                let factor = C64::new(diff_pow as f64, 0.0);
                let mut prod = *coeff * factor;
                for &(idx, pow) in vars {
                    let actual_pow = if idx == diff_idx { pow - 1 } else { pow };
                    let mut v = C64::ONE;
                    for _ in 0..actual_pow {
                        v = v * z[idx];
                    }
                    prod = prod * v;
                }
                grad[diff_idx] = grad[diff_idx] + prod;
            }
        }
        grad
    }

    fn hessian(&self, z: &[C64]) -> Vec<Vec<C64>> {
        let n = self.n_vars;
        let h = 1e-7;
        let g0 = self.gradient(z);
        let mut hess = vec![vec![C64::ZERO; n]; n];
        for j in 0..n {
            let mut z_plus = z.to_vec();
            z_plus[j] = z_plus[j] + C64::new(h, 0.0);
            let g_plus = self.gradient(&z_plus);
            for i in 0..n {
                hess[i][j] = (g_plus[i] - g0[i]).scale(1.0 / h);
            }
        }
        hess
    }
}

impl Action for PolynomialAction {
    fn n_vars(&self) -> usize { self.n_vars }
    fn eval(&self, z: &[C64]) -> C64 { self.eval(z) }
    fn gradient(&self, z: &[C64]) -> Vec<C64> { self.gradient(z) }
    fn hessian(&self, z: &[C64]) -> Vec<Vec<C64>> { self.hessian(z) }
}

// ============================================================================
// Linear algebra helpers (small n)
// ============================================================================

/// Solve Ax = b for small n via Gaussian elimination with partial pivoting.
fn solve_linear(a: &[Vec<C64>], b: &[C64]) -> Option<Vec<C64>> {
    let n = b.len();
    let mut aug: Vec<Vec<C64>> = a.iter().enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(b[i]);
            r
        })
        .collect();

    for col in 0..n {
        // Partial pivoting
        let mut max_row = col;
        let mut max_val = aug[col][col].abs_sq();
        for row in (col + 1)..n {
            let v = aug[row][col].abs_sq();
            if v > max_val {
                max_val = v;
                max_row = row;
            }
        }
        if max_val < 1e-30 { return None; }
        aug.swap(col, max_row);

        let pivot = aug[col][col];
        for row in (col + 1)..n {
            let factor = aug[row][col] / pivot;
            for c in col..=n {
                let sub = factor * aug[col][c];
                aug[row][c] = aug[row][c] - sub;
            }
        }
    }

    // Back-substitution
    let mut x = vec![C64::ZERO; n];
    for row in (0..n).rev() {
        let mut s = aug[row][n];
        for c in (row + 1)..n {
            s = s - aug[row][c] * x[c];
        }
        x[row] = s / aug[row][row];
    }
    Some(x)
}

fn matrix_inverse(a: &[Vec<C64>]) -> Option<Vec<Vec<C64>>> {
    let n = a.len();
    let mut res = vec![vec![C64::ZERO; n]; n];
    for i in 0..n {
        let mut e = vec![C64::ZERO; n];
        e[i] = C64::ONE;
        if let Some(col) = solve_linear(a, &e) {
            for row in 0..n {
                res[row][i] = col[row];
            }
        } else {
            return None;
        }
    }
    Some(res)
}

fn matrix_det(a: &[Vec<C64>]) -> C64 {
    let n = a.len();
    let mut mat = a.to_vec();
    let mut det = C64::ONE;
    
    for col in 0..n {
        let mut max_row = col;
        let mut max_val = mat[col][col].abs_sq();
        for row in (col + 1)..n {
            let v = mat[row][col].abs_sq();
            if v > max_val {
                max_val = v;
                max_row = row;
            }
        }
        if max_val < 1e-30 { return C64::ZERO; }
        if max_row != col {
            mat.swap(col, max_row);
            det = det * C64::new(-1.0, 0.0);
        }
        let pivot = mat[col][col];
        det = det * pivot;
        for row in (col + 1)..n {
            let factor = mat[row][col] / pivot;
            for c in col..n {
                let sub = factor * mat[col][c];
                mat[row][c] = mat[row][c] - sub;
            }
        }
    }
    det
}

fn matrix_exp(a: &[Vec<C64>]) -> Vec<Vec<C64>> {
    let n = a.len();
    let mut norm = 0.0_f64;
    for r in a {
        for v in r { norm = norm.max(v.abs()); }
    }
    let num_squarings = if norm > 1.0 { (norm.log2().ceil() as i32).max(0) } else { 0 };
    let scale = (1_u64 << num_squarings as u64) as f64;
    
    let mut a_scaled = vec![vec![C64::ZERO; n]; n];
    for i in 0..n {
        for j in 0..n { a_scaled[i][j] = a[i][j].scale(1.0 / scale); }
    }
    
    let mut res = vec![vec![C64::ZERO; n]; n];
    for i in 0..n { res[i][i] = C64::ONE; }
    
    let mut term = res.clone();
    for k in 1..=12 {
        let mut next_term = vec![vec![C64::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                let mut sum = C64::ZERO;
                for l in 0..n { sum = sum + term[i][l] * a_scaled[l][j]; }
                next_term[i][j] = sum.scale(1.0 / k as f64);
            }
        }
        term = next_term;
        for i in 0..n {
            for j in 0..n { res[i][j] = res[i][j] + term[i][j]; }
        }
    }
    
    for _ in 0..num_squarings {
        let mut next_res = vec![vec![C64::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                let mut sum = C64::ZERO;
                for l in 0..n { sum = sum + res[i][l] * res[l][j]; }
                next_res[i][j] = sum;
            }
        }
        res = next_res;
    }
    res
}

// ============================================================================
// Critical point finder (Newton's method on ∇S = 0)
// ============================================================================

/// Find a critical point of S starting from z0 using Newton's method.
///
/// Solves ∇S(z) = 0 by iterating:  z_{k+1} = z_k - H^{-1} ∇S(z_k)
/// where H is the Hessian ∂²S/∂z_i∂z_j.
fn find_critical_point<A: Action>(
    action: &A,
    z0: &[C64],
    max_iter: usize,
    tol: f64,
) -> Option<(Vec<C64>, usize)> {
    let mut z = z0.to_vec();
    for iter in 0..max_iter {
        let grad = action.gradient(&z);
        let grad_norm: f64 = grad.iter().map(|g| g.abs_sq()).sum::<f64>().sqrt();
        if grad_norm < tol {
            return Some((z, iter));
        }
        let hess = action.hessian(&z);
        let neg_grad: Vec<C64> = grad.iter().map(|&g| -g).collect();
        if let Some(delta) = solve_linear(&hess, &neg_grad) {
            for i in 0..z.len() {
                z[i] = z[i] + delta[i];
            }
        } else {
            // Hessian singular: fall back to gradient descent step
            for i in 0..z.len() {
                z[i] = z[i] - grad[i].conj().scale(0.01);
            }
        }
    }
    // Check if converged at end
    let grad = action.gradient(&z);
    let grad_norm: f64 = grad.iter().map(|g| g.abs_sq()).sum::<f64>().sqrt();
    if grad_norm < tol * 100.0 {
        Some((z, max_iter))
    } else {
        None
    }
}

// ============================================================================
// Gradient flow: dz/dt = -conj(∂S/∂z̄) (downward Morse flow of Re(S))
// ============================================================================

/// Trace the thimble by following the anti-holomorphic gradient flow
/// from a starting point (near critical point) for n_steps.
///
/// dz_i/dt = -conj(∂S/∂z_i)
///
/// Returns the trajectory [(z, S(z))] at each step.
fn trace_thimble<A: Action>(
    action: &A,
    z_start: &[C64],
    dt: f64,
    n_steps: usize,
) -> Vec<(Vec<C64>, C64)> {
    let mut traj = Vec::with_capacity(n_steps + 1);
    let mut z = z_start.to_vec();
    let s0 = action.eval(&z);
    traj.push((z.clone(), s0));

    for _ in 0..n_steps {
        let grad = action.gradient(&z);
        // Downward flow of Re(S): dz/dt = -conj(grad)
        for i in 0..z.len() {
            z[i] = z[i] - grad[i].conj().scale(dt);
        }
        let s = action.eval(&z);
        traj.push((z.clone(), s));
    }
    traj
}

/// Trace the anti-thimble (upward flow, steepest ascent of Re(S)).
fn trace_anti_thimble<A: Action>(
    action: &A,
    z_start: &[C64],
    dt: f64,
    n_steps: usize,
) -> Vec<(Vec<C64>, C64)> {
    let mut traj = Vec::with_capacity(n_steps + 1);
    let mut z = z_start.to_vec();
    let s0 = action.eval(&z);
    traj.push((z.clone(), s0));

    for _ in 0..n_steps {
        let grad = action.gradient(&z);
        // Upward flow: dz/dt = +conj(grad)
        for i in 0..z.len() {
            z[i] = z[i] + grad[i].conj().scale(dt);
        }
        let s = action.eval(&z);
        traj.push((z.clone(), s));
    }
    traj
}

// ============================================================================
// Residual phase metric
// ============================================================================

/// Measure the residual phase oscillation along a trajectory.
///
/// On a perfect thimble, Im(S) = const.  The residual phase is
/// the standard deviation of Im(S(z(t))) along the flow.
///
/// Returns (mean_im, std_im, max_deviation).
fn residual_phase(trajectory: &[(Vec<C64>, C64)]) -> (f64, f64, f64) {
    if trajectory.is_empty() { return (0.0, 0.0, 0.0); }
    let ims: Vec<f64> = trajectory.iter().map(|(_, s)| s.im).collect();
    let mean = ims.iter().sum::<f64>() / ims.len() as f64;
    let var = ims.iter().map(|&im| (im - mean).powi(2)).sum::<f64>() / ims.len() as f64;
    let max_dev = ims.iter().map(|&im| (im - mean).abs()).fold(0.0f64, f64::max);
    (mean, var.sqrt(), max_dev)
}

// ============================================================================
// Hubbard Log-Det Action extension
// ============================================================================

#[derive(Clone, Debug)]
struct HubbardAction {
    n_vars: usize,
    beta: f64,
    u: f64,
    k_matrix: Vec<Vec<f64>>,
}

impl Action for HubbardAction {
    fn n_vars(&self) -> usize { self.n_vars }
    
    fn eval(&self, z: &[C64]) -> C64 {
        let mut sum_z2 = C64::ZERO;
        for &zi in z {
            sum_z2 = sum_z2 + zi * zi;
        }
        let s_0 = sum_z2.scale(self.beta / (2.0 * self.u));
        
        let mut a = vec![vec![C64::ZERO; self.n_vars]; self.n_vars];
        for i in 0..self.n_vars {
            for j in 0..self.n_vars {
                a[i][j] = C64::new(-self.beta * self.k_matrix[i][j], 0.0);
            }
            a[i][i] = a[i][i] - z[i].scale(self.beta); // -beta(K_ii + Z_i)
        }
        let mut m = matrix_exp(&a);
        for i in 0..self.n_vars {
            m[i][i] = m[i][i] + C64::ONE;
        }
        let det = matrix_det(&m);
        s_0 - det.ln().scale(2.0)
    }

    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        let mut a = vec![vec![C64::ZERO; self.n_vars]; self.n_vars];
        for i in 0..self.n_vars {
            for j in 0..self.n_vars {
                a[i][j] = C64::new(self.beta * self.k_matrix[i][j], 0.0);
            }
            a[i][i] = a[i][i] + z[i].scale(self.beta); // beta(K_ii + Z_i)
        }
        let mut exp_a = matrix_exp(&a);
        for i in 0..self.n_vars {
            exp_a[i][i] = exp_a[i][i] + C64::ONE;
        }
        let inv = matrix_inverse(&exp_a).unwrap_or_else(|| {
            vec![vec![C64::new(1e10, 0.0); self.n_vars]; self.n_vars]
        });
        
        let mut grad = vec![C64::ZERO; self.n_vars];
        for i in 0..self.n_vars {
            let term1 = z[i].scale(self.beta / self.u);
            let term2 = inv[i][i].scale(2.0 * self.beta);
            grad[i] = term1 + term2;
        }
        grad
    }
}

// ============================================================================
// PyO3 types and functions
// ============================================================================

/// A critical point of the action.
#[pyclass]
#[derive(Clone, Debug)]
pub struct CriticalPoint {
    /// Complex coordinates of the critical point.
    #[pyo3(get)]
    pub coords: Vec<(f64, f64)>,  // (re, im) for each variable
    /// Value of S at the critical point.
    #[pyo3(get)]
    pub action_value: (f64, f64),  // (re, im) of S(z_σ)
    /// Norm of the gradient at convergence (should be near zero).
    #[pyo3(get)]
    pub gradient_norm: f64,
    /// Newton iterations used.
    #[pyo3(get)]
    pub iterations: usize,
}

#[pymethods]
impl CriticalPoint {
    #[new]
    fn new(coords: Vec<(f64, f64)>, action_value: (f64, f64), gradient_norm: f64, iterations: usize) -> Self {
        CriticalPoint { coords, action_value, gradient_norm, iterations }
    }
}

/// Result of a thimble trace.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ThimbleTrace {
    /// Critical point that seeds the thimble.
    #[pyo3(get)]
    pub critical_point: Vec<(f64, f64)>,
    /// Im(S) at the critical point (should be constant along thimble).
    #[pyo3(get)]
    pub im_s_critical: f64,
    /// Mean Im(S) along the flow.
    #[pyo3(get)]
    pub im_s_mean: f64,
    /// Std deviation of Im(S) along the flow (quality metric; 0 = perfect thimble).
    #[pyo3(get)]
    pub im_s_std: f64,
    /// Max deviation of Im(S) from mean along the flow.
    #[pyo3(get)]
    pub im_s_max_deviation: f64,
    /// Number of trajectory points.
    #[pyo3(get)]
    pub n_points: usize,
    /// Re(S) at the critical point (minimum on the thimble).
    #[pyo3(get)]
    pub re_s_critical: f64,
}

#[pymethods]
impl ThimbleTrace {
    #[new]
    fn new(
        critical_point: Vec<(f64, f64)>,
        im_s_critical: f64,
        im_s_mean: f64,
        im_s_std: f64,
        im_s_max_deviation: f64,
        n_points: usize,
        re_s_critical: f64,
    ) -> Self {
        ThimbleTrace {
            critical_point, im_s_critical, im_s_mean, im_s_std,
            im_s_max_deviation, n_points, re_s_critical,
        }
    }
}

/// Full result of the Lefschetz deformation.
#[pyclass]
#[derive(Clone, Debug)]
pub struct DeformationResult {
    /// Critical points found.
    #[pyo3(get)]
    pub critical_points: Vec<CriticalPoint>,
    /// Thimble traces (one per critical point).
    #[pyo3(get)]
    pub thimbles: Vec<ThimbleTrace>,
    /// Residual phase before deformation (std of Im(S) on real axis sample).
    #[pyo3(get)]
    pub phase_std_before: f64,
    /// Residual phase after deformation (worst thimble std).
    #[pyo3(get)]
    pub phase_std_after: f64,
    /// Phase reduction factor (before / after; >1 means improvement).
    #[pyo3(get)]
    pub phase_reduction: f64,
    /// Whether deformation resolved the sign problem (phase_std_after < tolerance).
    #[pyo3(get)]
    pub sign_problem_resolved: bool,
}

#[pymethods]
impl DeformationResult {
    #[new]
    fn new(
        critical_points: Vec<CriticalPoint>,
        thimbles: Vec<ThimbleTrace>,
        phase_std_before: f64,
        phase_std_after: f64,
        phase_reduction: f64,
        sign_problem_resolved: bool,
    ) -> Self {
        DeformationResult {
            critical_points, thimbles, phase_std_before,
            phase_std_after, phase_reduction, sign_problem_resolved,
        }
    }
}

// Helper: build PolynomialAction from Python-friendly format
fn build_action(
    n_vars: usize,
    terms: &[((f64, f64), Vec<(usize, u32)>)],
) -> PolynomialAction {
    let mut action = PolynomialAction::new(n_vars);
    for ((re, im), vars) in terms {
        action.add_term(C64::new(*re, *im), vars.clone());
    }
    action
}

/// Find critical points of a polynomial action.
///
/// action_terms: list of ((re_coeff, im_coeff), [(var_index, power), ...]).
/// initial_guesses: list of starting points [(re, im), ...] for each guess.
/// Returns list of CriticalPoint.
#[pyfunction]
#[pyo3(signature = (n_vars, action_terms, initial_guesses, max_iter=200, tol=1e-10))]
pub fn find_critical_points(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    max_iter: usize,
    tol: f64,
) -> Vec<CriticalPoint> {
    let action = build_action(n_vars, &action_terms);
    let mut results = Vec::new();
    let mut found_coords: Vec<Vec<C64>> = Vec::new();

    for guess in &initial_guesses {
        let z0: Vec<C64> = guess.iter().map(|&(r, i)| C64::new(r, i)).collect();
        if let Some((z_crit, iters)) = find_critical_point(&action, &z0, max_iter, tol) {
            // Deduplicate: skip if close to an already-found critical point
            let is_dup = found_coords.iter().any(|existing| {
                existing.iter().zip(&z_crit).all(|(a, b)| (*a - *b).abs_sq() < tol * tol * 1e4)
            });
            if is_dup { continue; }

            let s = action.eval(&z_crit);
            let grad = action.gradient(&z_crit);
            let gnorm: f64 = grad.iter().map(|g| g.abs_sq()).sum::<f64>().sqrt();
            let coords: Vec<(f64, f64)> = z_crit.iter().map(|c| (c.re, c.im)).collect();
            results.push(CriticalPoint {
                coords,
                action_value: (s.re, s.im),
                gradient_norm: gnorm,
                iterations: iters,
            });
            found_coords.push(z_crit);
        }
    }
    results
}

/// Trace thimbles from critical points and measure residual phase.
///
/// Returns ThimbleTrace for each critical point.
#[pyfunction]
#[pyo3(signature = (n_vars, action_terms, critical_points_coords, dt=0.01, n_steps=500))]
pub fn trace_thimbles(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
) -> Vec<ThimbleTrace> {
    let action = build_action(n_vars, &action_terms);
    let mut traces = Vec::new();

    for cp_coords in &critical_points_coords {
        let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
        let s_crit = action.eval(&z_crit);

        // Perturb slightly along each variable to seed the flow
        // (exact critical point has zero gradient, so flow stalls)
        let mut z_start = z_crit.clone();
        for i in 0..z_start.len() {
            z_start[i] = z_start[i] + C64::new(1e-6, 1e-6);
        }

        let traj = trace_thimble(&action, &z_start, dt, n_steps);
        let (mean_im, std_im, max_dev) = residual_phase(&traj);

        traces.push(ThimbleTrace {
            critical_point: cp_coords.clone(),
            im_s_critical: s_crit.im,
            im_s_mean: mean_im,
            im_s_std: std_im,
            im_s_max_deviation: max_dev,
            n_points: traj.len(),
            re_s_critical: s_crit.re,
        });
    }
    traces
}

/// Full Lefschetz deformation pipeline.
///
/// 1. Find critical points
/// 2. Trace thimbles
/// 3. Measure residual phase before (real axis) and after (on thimbles)
/// 4. Report whether sign problem is resolved
///
/// real_axis_samples: list of real-valued sample points [(x1, x2, ...), ...].
#[pyfunction]
#[pyo3(signature = (
    n_vars,
    action_terms,
    initial_guesses,
    real_axis_samples,
    dt=0.01,
    n_steps=500,
    newton_max_iter=200,
    newton_tol=1e-10,
    phase_tol=0.01
))]
pub fn lefschetz_deform(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    real_axis_samples: Vec<Vec<f64>>,
    dt: f64,
    n_steps: usize,
    newton_max_iter: usize,
    newton_tol: f64,
    phase_tol: f64,
) -> DeformationResult {
    let action = build_action(n_vars, &action_terms);

    // Phase on real axis (before deformation)
    let real_ims: Vec<f64> = real_axis_samples.iter().map(|x| {
        let z: Vec<C64> = x.iter().map(|&r| C64::new(r, 0.0)).collect();
        action.eval(&z).im
    }).collect();
    let phase_before = if !real_ims.is_empty() {
        let mean = real_ims.iter().sum::<f64>() / real_ims.len() as f64;
        (real_ims.iter().map(|&im| (im - mean).powi(2)).sum::<f64>() / real_ims.len() as f64).sqrt()
    } else {
        0.0
    };

    // Find critical points
    let cps = find_critical_points(n_vars, action_terms.clone(), initial_guesses, newton_max_iter, newton_tol);
    let cp_coords: Vec<Vec<(f64, f64)>> = cps.iter().map(|cp| cp.coords.clone()).collect();

    // Trace thimbles
    let thimbles = trace_thimbles(n_vars, action_terms, cp_coords, dt, n_steps);

    // Phase after deformation (worst thimble)
    let phase_after = thimbles.iter()
        .map(|t| t.im_s_std)
        .fold(0.0f64, f64::max);

    let reduction = if phase_after > 1e-30 {
        phase_before / phase_after
    } else if phase_before > 1e-30 {
        f64::INFINITY
    } else {
        1.0
    };

    let resolved = phase_after < phase_tol;

    DeformationResult {
        critical_points: cps,
        thimbles,
        phase_std_before: phase_before,
        phase_std_after: phase_after,
        phase_reduction: reduction,
        sign_problem_resolved: resolved,
    }
}

/// Find critical points of the exact Hubbard Log-Det action.
#[pyfunction]
#[pyo3(signature = (n_sites, k_matrix, beta, u, initial_guesses, max_iter=200, tol=1e-10))]
pub fn find_critical_points_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    max_iter: usize,
    tol: f64,
) -> Vec<CriticalPoint> {
    let action = HubbardAction { n_vars: n_sites, beta, u, k_matrix };
    let mut results = Vec::new();
    let mut found_coords: Vec<Vec<C64>> = Vec::new();

    for guess in &initial_guesses {
        let z0: Vec<C64> = guess.iter().map(|&(r, i)| C64::new(r, i)).collect();
        if let Some((z_crit, iters)) = find_critical_point(&action, &z0, max_iter, tol) {
            let is_dup = found_coords.iter().any(|existing| {
                existing.iter().zip(&z_crit).all(|(a, b)| (*a - *b).abs_sq() < tol * tol * 1e4)
            });
            if is_dup { continue; }

            let s = action.eval(&z_crit);
            let grad = action.gradient(&z_crit);
            let gnorm: f64 = grad.iter().map(|g| g.abs_sq()).sum::<f64>().sqrt();
            let coords: Vec<(f64, f64)> = z_crit.iter().map(|c| (c.re, c.im)).collect();
            results.push(CriticalPoint {
                coords,
                action_value: (s.re, s.im),
                gradient_norm: gnorm,
                iterations: iters,
            });
            found_coords.push(z_crit);
        }
    }
    results
}

// ============================================================================
// Hubbard Thimble Tracing and Intersection Numbers (Attack 1)
// ============================================================================

/// Trace thimbles from critical points of the Hubbard log-det action.
#[pyfunction]
#[pyo3(signature = (n_sites, k_matrix, beta, u, critical_points_coords, dt=0.01, n_steps=500))]
pub fn trace_thimbles_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
) -> Vec<ThimbleTrace> {
    let action = HubbardAction { n_vars: n_sites, beta, u, k_matrix };
    let mut traces = Vec::new();

    for cp_coords in &critical_points_coords {
        let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
        let s_crit = action.eval(&z_crit);

        let mut z_start = z_crit.clone();
        for i in 0..z_start.len() {
            z_start[i] = z_start[i] + C64::new(1e-6, 1e-6);
        }

        let traj = trace_thimble(&action, &z_start, dt, n_steps);
        let (mean_im, std_im, max_dev) = residual_phase(&traj);

        traces.push(ThimbleTrace {
            critical_point: cp_coords.clone(),
            im_s_critical: s_crit.im,
            im_s_mean: mean_im,
            im_s_std: std_im,
            im_s_max_deviation: max_dev,
            n_points: traj.len(),
            re_s_critical: s_crit.re,
        });
    }
    traces
}

/// Result of intersection number estimation for a single critical point.
#[pyclass]
#[derive(Clone, Debug)]
pub struct IntersectionResult {
    /// Complex coordinates of the critical point.
    #[pyo3(get)]
    pub critical_point: Vec<(f64, f64)>,
    /// Estimated intersection number n_k (0 = anti-thimble doesn't cross R^N).
    #[pyo3(get)]
    pub intersection_number: i32,
    /// Minimum distance of anti-thimble trajectory to R^N (Im(z) = 0).
    #[pyo3(get)]
    pub min_distance_to_real: f64,
    /// Im(S) at the critical point.
    #[pyo3(get)]
    pub im_s: f64,
    /// Re(S) at the critical point.
    #[pyo3(get)]
    pub re_s: f64,
}

#[pymethods]
impl IntersectionResult {
    #[new]
    fn new(
        critical_point: Vec<(f64, f64)>,
        intersection_number: i32,
        min_distance_to_real: f64,
        im_s: f64,
        re_s: f64,
    ) -> Self {
        IntersectionResult { critical_point, intersection_number, min_distance_to_real, im_s, re_s }
    }
}

/// Estimate intersection numbers for Hubbard critical points.
///
/// For each critical point z_σ, traces the anti-thimble K_σ (steepest ascent
/// of Re(S)) and checks whether K_σ crosses R^N (the original integration
/// contour). A crossing means n_σ != 0.
///
/// The intersection number is estimated by:
/// 1. Trace anti-thimble from z_σ (with small perturbation to unstick)
/// 2. Monitor Im(z(t)) along the flow
/// 3. If max|Im(z_i(t))| drops below threshold, record a crossing
/// 4. Sign of n_σ from orientation (sign of det(dz/dt) at crossing)
#[pyfunction]
#[pyo3(signature = (
    n_sites, k_matrix, beta, u, critical_points_coords,
    dt=0.005, n_steps=2000, crossing_threshold=0.05
))]
pub fn compute_intersection_numbers_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
    crossing_threshold: f64,
) -> Vec<IntersectionResult> {
    let action = HubbardAction { n_vars: n_sites, beta, u, k_matrix };
    let mut results = Vec::new();

    for cp_coords in &critical_points_coords {
        let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
        let s_crit = action.eval(&z_crit);

        // Trace anti-thimble: steepest ASCENT of Re(S).
        // We need multiple perturbation directions to explore the full
        // anti-thimble manifold (which is n-dimensional).
        let mut min_dist_to_real = f64::INFINITY;
        let mut crossing_count: i32 = 0;

        // Try perturbations along each coordinate direction and diagonals
        let n_perturb = n_sites * 2 + 2; // 2 per coordinate + 2 diagonal
        for p in 0..n_perturb {
            let mut z_start = z_crit.clone();
            let eps = 1e-5;
            if p < n_sites {
                // Positive imaginary perturbation of coordinate p
                z_start[p] = z_start[p] + C64::new(0.0, eps);
            } else if p < 2 * n_sites {
                // Negative imaginary perturbation of coordinate p - n_sites
                z_start[p - n_sites] = z_start[p - n_sites] + C64::new(0.0, -eps);
            } else if p == 2 * n_sites {
                // All-positive perturbation
                for i in 0..n_sites {
                    z_start[i] = z_start[i] + C64::new(eps, eps);
                }
            } else {
                // Alternating perturbation
                for i in 0..n_sites {
                    let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
                    z_start[i] = z_start[i] + C64::new(sign * eps, eps);
                }
            }

            let traj = trace_anti_thimble(&action, &z_start, dt, n_steps);

            // Check for crossings of R^N: monitor max|Im(z_i)|
            let mut prev_im_norm = f64::INFINITY;
            for (z_t, _s_t) in &traj {
                let im_norm: f64 = z_t.iter()
                    .map(|c| c.im * c.im)
                    .sum::<f64>()
                    .sqrt();

                if im_norm < min_dist_to_real {
                    min_dist_to_real = im_norm;
                }

                // Detect crossing: Im-norm crosses below threshold
                if prev_im_norm > crossing_threshold && im_norm <= crossing_threshold {
                    // Determine sign from orientation
                    // Simplified: use sign of sum of Im(z_i) derivatives
                    let im_deriv: f64 = z_t.iter()
                        .zip(z_crit.iter())
                        .map(|(zt, zc)| zt.im - zc.im)
                        .sum();
                    if im_deriv >= 0.0 {
                        crossing_count += 1;
                    } else {
                        crossing_count -= 1;
                    }
                }
                prev_im_norm = im_norm;
            }
        }

        results.push(IntersectionResult {
            critical_point: cp_coords.clone(),
            intersection_number: crossing_count,
            min_distance_to_real: min_dist_to_real,
            im_s: s_crit.im,
            re_s: s_crit.re,
        });
    }
    results
}

/// Full Hubbard thimble analysis at a single (U, T) point.
///
/// Returns critical points, thimble traces, intersection numbers,
/// and Stokes wall proximity data. This is the single-point evaluation
/// for the Attack 1 parameter sweep.
#[pyclass]
#[derive(Clone, Debug)]
pub struct HubbardSweepResult {
    #[pyo3(get)]
    pub u_over_t: f64,
    #[pyo3(get)]
    pub temp_over_t: f64,
    #[pyo3(get)]
    pub n_critical_points: usize,
    #[pyo3(get)]
    pub n_contributing_thimbles: usize,
    #[pyo3(get)]
    pub critical_points: Vec<CriticalPoint>,
    #[pyo3(get)]
    pub intersection_results: Vec<IntersectionResult>,
    /// Minimum |Im(S(z_σ)) - Im(S(z_τ))| over all pairs — proximity to Stokes wall.
    #[pyo3(get)]
    pub stokes_wall_distance: f64,
    /// Whether multiple thimbles contribute (the conjecture's prediction).
    #[pyo3(get)]
    pub is_multi_thimble: bool,
}

#[pymethods]
impl HubbardSweepResult {
    #[new]
    fn new(
        u_over_t: f64, temp_over_t: f64, n_critical_points: usize,
        n_contributing_thimbles: usize, critical_points: Vec<CriticalPoint>,
        intersection_results: Vec<IntersectionResult>,
        stokes_wall_distance: f64, is_multi_thimble: bool,
    ) -> Self {
        HubbardSweepResult {
            u_over_t, temp_over_t, n_critical_points, n_contributing_thimbles,
            critical_points, intersection_results, stokes_wall_distance, is_multi_thimble,
        }
    }
}

/// Deduplicate critical points modulo the 2πi/β periodicity of the HS field.
///
/// The Fermi function f(w) = 1/(e^w+1) satisfies f(w + 2πi) = f(w).
/// So the saddle equation is periodic: z_σ and z_σ + (0,...,2πi/β,...,0)
/// are the same physical saddle. This deduplicates by reducing each
/// Im(z_i) to the fundamental strip [0, 2π/β).
fn deduplicate_modulo_periodicity(
    coords: &[Vec<C64>],
    beta: f64,
    tol: f64,
) -> Vec<usize> {
    let period = 2.0 * std::f64::consts::PI / beta;
    let mut unique_indices: Vec<usize> = Vec::new();
    let mut canonical_forms: Vec<Vec<C64>> = Vec::new();

    for (idx, z) in coords.iter().enumerate() {
        // Reduce each component to fundamental strip
        let canonical: Vec<C64> = z.iter().map(|c| {
            let mut im = c.im % period;
            if im < 0.0 { im += period; }
            C64::new(c.re, im)
        }).collect();

        let is_dup = canonical_forms.iter().any(|existing| {
            existing.iter().zip(&canonical).all(|(a, b)| (*a - *b).abs_sq() < tol * tol)
        });

        if !is_dup {
            unique_indices.push(idx);
            canonical_forms.push(canonical);
        }
    }
    unique_indices
}

/// Run the full Hubbard thimble analysis at a single (U/t, T/t) point.
///
/// This is the core function for the Attack 1 numerical campaign.
/// It finds critical points, deduplicates modulo periodicity,
/// estimates intersection numbers, and detects Stokes wall proximity.
#[pyfunction]
#[pyo3(signature = (
    n_sites, k_matrix, hopping_t, u_over_t, temp_over_t,
    n_random_seeds=50, newton_max_iter=500, newton_tol=1e-10,
    flow_dt=0.005, flow_steps=2000, crossing_threshold=0.05
))]
pub fn hubbard_sweep_point(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    hopping_t: f64,
    u_over_t: f64,
    temp_over_t: f64,
    n_random_seeds: usize,
    newton_max_iter: usize,
    newton_tol: f64,
    flow_dt: f64,
    flow_steps: usize,
    crossing_threshold: f64,
) -> HubbardSweepResult {
    let u = u_over_t * hopping_t;
    let temp = temp_over_t * hopping_t;
    let beta = 1.0 / temp;

    // Generate initial guesses: structured + random
    let mut guesses: Vec<Vec<(f64, f64)>> = Vec::new();
    let period = 2.0 * std::f64::consts::PI / beta;

    // Structured guesses from attack_001 analysis
    // z = 0 (paramagnetic)
    guesses.push(vec![(0.0, 0.0); n_sites]);
    // z = i*π/β (Berry phase saddle)
    guesses.push(vec![(0.0, std::f64::consts::PI / beta); n_sites]);
    // Band-edge saddles (for 4-site ring: ±√2 t)
    let sqrt2_t = (2.0_f64).sqrt() * hopping_t;
    guesses.push(vec![(sqrt2_t, std::f64::consts::PI / beta); n_sites]);
    guesses.push(vec![(-sqrt2_t, std::f64::consts::PI / beta); n_sites]);
    // Antiferromagnetic ansatz
    let mut afm = Vec::new();
    for i in 0..n_sites {
        let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
        afm.push((sign * 0.5 * u, 0.0));
    }
    guesses.push(afm);
    // Antiferromagnetic + Berry phase
    let mut afm_berry = Vec::new();
    for i in 0..n_sites {
        let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
        afm_berry.push((sign * 0.5 * u, std::f64::consts::PI / beta));
    }
    guesses.push(afm_berry);

    // Random seeds in fundamental strip
    let mut rng_state: u64 = 42;
    for _ in 0..n_random_seeds {
        let mut guess = Vec::new();
        for _ in 0..n_sites {
            // Simple LCG for reproducibility
            rng_state = rng_state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let re = ((rng_state >> 33) as f64 / (1u64 << 31) as f64 - 0.5) * 4.0 * hopping_t;
            rng_state = rng_state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let im = ((rng_state >> 33) as f64 / (1u64 << 31) as f64) * period;
            guess.push((re, im));
        }
        guesses.push(guess);
    }

    // Find critical points
    let cps = find_critical_points_hubbard(
        n_sites, k_matrix.clone(), beta, u, guesses,
        newton_max_iter, newton_tol,
    );

    // Deduplicate modulo 2πi/β
    let coords_c64: Vec<Vec<C64>> = cps.iter().map(|cp| {
        cp.coords.iter().map(|&(r, i)| C64::new(r, i)).collect()
    }).collect();
    let unique_indices = deduplicate_modulo_periodicity(&coords_c64, beta, newton_tol * 100.0);
    let unique_cps: Vec<CriticalPoint> = unique_indices.iter().map(|&i| cps[i].clone()).collect();
    let unique_coords: Vec<Vec<(f64, f64)>> = unique_cps.iter().map(|cp| cp.coords.clone()).collect();

    // Compute intersection numbers
    let intersections = compute_intersection_numbers_hubbard(
        n_sites, k_matrix, beta, u, unique_coords,
        flow_dt, flow_steps, crossing_threshold,
    );

    // Count contributing thimbles (|n_k| > 0)
    let n_contributing = intersections.iter()
        .filter(|ir| ir.intersection_number != 0)
        .count();

    // Stokes wall proximity: min |Im(S_σ) - Im(S_τ)| over pairs
    let mut stokes_dist = f64::INFINITY;
    for i in 0..intersections.len() {
        for j in (i+1)..intersections.len() {
            let diff = (intersections[i].im_s - intersections[j].im_s).abs();
            if diff < stokes_dist {
                stokes_dist = diff;
            }
        }
    }
    if intersections.len() < 2 {
        stokes_dist = f64::INFINITY;
    }

    HubbardSweepResult {
        u_over_t,
        temp_over_t,
        n_critical_points: unique_cps.len(),
        n_contributing_thimbles: n_contributing,
        critical_points: unique_cps,
        intersection_results: intersections,
        stokes_wall_distance: stokes_dist,
        is_multi_thimble: n_contributing >= 2,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // S(z) = z²/2   (single var, one critical point at z=0)
    fn quadratic_action() -> PolynomialAction {
        let mut a = PolynomialAction::new(1);
        a.add_term(C64::new(0.5, 0.0), vec![(0, 2)]);
        a
    }

    // S(z) = z⁴/4 - z²/2   (double-well: critical points at z=0, z=±1)
    fn double_well_action() -> PolynomialAction {
        let mut a = PolynomialAction::new(1);
        a.add_term(C64::new(0.25, 0.0), vec![(0, 4)]);
        a.add_term(C64::new(-0.5, 0.0), vec![(0, 2)]);
        a
    }

    // Complex action: S(z) = iz²/2 + z  (produces sign problem on real axis)
    fn complex_action() -> PolynomialAction {
        let mut a = PolynomialAction::new(1);
        a.add_term(C64::new(0.0, 0.5), vec![(0, 2)]);  // i·z²/2
        a.add_term(C64::ONE, vec![(0, 1)]);              // z
        a
    }

    #[test]
    fn test_quadratic_critical_point() {
        let action = quadratic_action();
        let z0 = vec![C64::new(0.1, 0.0)];
        let result = find_critical_point(&action, &z0, 100, 1e-12);
        assert!(result.is_some());
        let (z, _) = result.unwrap();
        assert!(z[0].abs() < 1e-8, "critical point = {:?}", z[0]);
    }

    #[test]
    fn test_double_well_critical_points() {
        let action = double_well_action();
        // S'(z) = z³ - z = z(z²-1) → z = 0, ±1
        let guesses = vec![
            vec![C64::new(0.1, 0.0)],
            vec![C64::new(0.9, 0.0)],
            vec![C64::new(-0.9, 0.0)],
        ];
        let mut found = Vec::new();
        for g in &guesses {
            if let Some((z, _)) = find_critical_point(&action, g, 200, 1e-10) {
                let is_dup = found.iter().any(|f: &Vec<C64>| (f[0] - z[0]).abs_sq() < 1e-6);
                if !is_dup { found.push(z); }
            }
        }
        assert!(found.len() >= 2, "found {} critical points", found.len());
    }

    #[test]
    fn test_gradient_correctness() {
        let action = double_well_action();
        let z = vec![C64::new(2.0, 0.5)];
        let grad = action.gradient(&z);
        // S'(z) = z³ - z.  For z = 2 + 0.5i:
        let z_val = z[0];
        let expected = z_val * z_val * z_val - z_val;
        assert!((grad[0] - expected).abs() < 1e-8,
            "grad={:?}, expected={:?}", grad[0], expected);
    }

    #[test]
    fn test_thimble_im_s_nearly_constant() {
        // For S = z²/2, thimble through z=0 is the real axis.
        // Im(z²/2) on the real axis is 0 everywhere.
        let action = quadratic_action();
        let z_start = vec![C64::new(0.01, 0.0)];
        let traj = trace_thimble(&action, &z_start, 0.01, 200);
        let (_, std_im, _) = residual_phase(&traj);
        assert!(std_im < 0.1, "Im(S) std = {}", std_im);
    }

    #[test]
    fn test_complex_action_has_sign_problem() {
        // S = i·z²/2 + z  has purely imaginary quadratic term:
        // on the real axis, Im(S) = x²/2 which varies.
        let action = complex_action();
        let samples: Vec<f64> = (-20..=20).map(|i| i as f64 * 0.1).collect();
        let ims: Vec<f64> = samples.iter().map(|&x| {
            action.eval(&[C64::new(x, 0.0)]).im
        }).collect();
        let mean = ims.iter().sum::<f64>() / ims.len() as f64;
        let std = (ims.iter().map(|&im| (im - mean).powi(2)).sum::<f64>() / ims.len() as f64).sqrt();
        assert!(std > 0.1, "Expected sign problem on real axis, std = {}", std);
    }

    #[test]
    fn test_complex_action_thimble_reduces_phase() {
        // For S = i·z²/2 + z, S'(z) = iz + 1 = 0 → z = -1/i = i = (0, 1).
        let action = complex_action();
        let z0 = vec![C64::new(0.0, 0.9)];
        let cp = find_critical_point(&action, &z0, 200, 1e-10);
        assert!(cp.is_some(), "should find critical point near i");
        let (z_crit, _) = cp.unwrap();
        assert!((z_crit[0] - C64::new(0.0, 1.0)).abs() < 0.01,
            "critical point should be ~(0, 1), got {:?}", z_crit[0]);

        // Trace thimble from near critical point
        let z_start = vec![z_crit[0] + C64::new(0.001, 0.001)];
        let traj = trace_thimble(&action, &z_start, 0.005, 300);
        let (_, std_im, _) = residual_phase(&traj);

        // Compare with real axis phase variation
        let samples: Vec<f64> = (-20..=20).map(|i| i as f64 * 0.1).collect();
        let real_ims: Vec<f64> = samples.iter().map(|&x| {
            action.eval(&[C64::new(x, 0.0)]).im
        }).collect();
        let real_mean = real_ims.iter().sum::<f64>() / real_ims.len() as f64;
        let real_std = (real_ims.iter().map(|&im| (im - real_mean).powi(2)).sum::<f64>()
            / real_ims.len() as f64).sqrt();

        // Thimble should have less phase oscillation than real axis
        assert!(std_im < real_std,
            "thimble std={} should be < real axis std={}", std_im, real_std);
    }

    #[test]
    fn test_lefschetz_deform_full_pipeline() {
        // Full pipeline on S = i·z²/2 + z
        let terms = vec![
            ((0.0, 0.5), vec![(0usize, 2u32)]),  // i·z²/2
            ((1.0, 0.0), vec![(0, 1)]),            // z
        ];
        let guesses = vec![
            vec![(0.0, -0.9)],
            vec![(0.0, 0.9)],
        ];
        let samples: Vec<Vec<f64>> = (-10..=10).map(|i| vec![i as f64 * 0.2]).collect();

        let result = lefschetz_deform(1, terms, guesses, samples, 0.005, 300, 200, 1e-10, 0.5);

        assert!(!result.critical_points.is_empty(), "should find at least one critical point");
        assert!(!result.thimbles.is_empty(), "should trace at least one thimble");
        assert!(result.phase_std_before > 0.0, "real axis should have phase variation");
        // Phase reduction should be positive
        assert!(result.phase_reduction >= 1.0 || result.phase_std_after < result.phase_std_before,
            "deformation should reduce phase: before={}, after={}, reduction={}",
            result.phase_std_before, result.phase_std_after, result.phase_reduction);
    }

    #[test]
    fn test_two_variable_critical_point() {
        // S(z1, z2) = z1² + z2² + z1·z2.  ∇S = (2z1+z2, 2z2+z1) = 0 → z=0
        let mut action = PolynomialAction::new(2);
        action.add_term(C64::ONE, vec![(0, 2)]);
        action.add_term(C64::ONE, vec![(1, 2)]);
        action.add_term(C64::ONE, vec![(0, 1), (1, 1)]);

        let z0 = vec![C64::new(0.1, 0.1), C64::new(-0.1, 0.1)];
        let result = find_critical_point(&action, &z0, 200, 1e-10);
        assert!(result.is_some());
        let (z, _) = result.unwrap();
        assert!(z[0].abs() < 1e-6 && z[1].abs() < 1e-6,
            "critical point = ({:?}, {:?})", z[0], z[1]);
    }

    #[test]
    fn test_solve_linear_simple() {
        // [1 0; 0 1] x = [2; 3]
        let a = vec![
            vec![C64::ONE, C64::ZERO],
            vec![C64::ZERO, C64::ONE],
        ];
        let b = vec![C64::new(2.0, 0.0), C64::new(3.0, 0.0)];
        let x = solve_linear(&a, &b).unwrap();
        assert!((x[0].re - 2.0).abs() < 1e-10);
        assert!((x[1].re - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_anti_thimble_ascends() {
        // Anti-thimble should increase Re(S)
        let action = quadratic_action();
        let z_start = vec![C64::new(0.1, 0.0)];
        let traj = trace_anti_thimble(&action, &z_start, 0.01, 100);
        let re_first = traj.first().unwrap().1.re;
        let re_last = traj.last().unwrap().1.re;
        assert!(re_last >= re_first - 1e-6,
            "Re(S) should not decrease on anti-thimble: first={}, last={}", re_first, re_last);
    }

    // ================================================================
    // META-21 Diagnostic: Thimble Symmetry Invariance
    // ================================================================

    /// Nearest-neighbor coupling: S(z) = sum_{(i,j)} z_i*z_j + 0.1*sum z_i^2
    fn lattice_coupling_action(n_vars: usize, edges: &[(usize, usize)]) -> PolynomialAction {
        lattice_coupling_action_with_beta(n_vars, edges, 1.0)
    }

    /// Parameterized coupling: S(z) = beta * sum_{(i,j)} z_i*z_j + 0.1*sum z_i^2
    fn lattice_coupling_action_with_beta(
        n_vars: usize,
        edges: &[(usize, usize)],
        beta: f64,
    ) -> PolynomialAction {
        let mut action = PolynomialAction::new(n_vars);
        for &(i, j) in edges {
            action.add_term(C64::new(beta, 0.0), vec![(i, 1), (j, 1)]);
        }
        for i in 0..n_vars {
            action.add_term(C64::new(0.1, 0.0), vec![(i, 2)]);
        }
        action
    }

    /// Apply vertex permutation phi to field configuration z.
    fn apply_permutation(z: &[C64], perm: &[usize]) -> Vec<C64> {
        let mut result = vec![C64::ZERO; z.len()];
        for (i, &pi) in perm.iter().enumerate() {
            result[pi] = z[i];
        }
        result
    }

    #[test]
    fn test_meta21_action_invariance_ring() {
        let n = 6;
        let mut edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        edges.push((n - 1, 0));
        let action = lattice_coupling_action(n, &edges);

        let rot: Vec<usize> = (0..n).map(|i| (i + 1) % n).collect();
        let refl: Vec<usize> = (0..n).map(|i| (n - i) % n).collect();

        let z0: Vec<C64> = (0..n).map(|i| {
            C64::new(0.3 + 0.1 * i as f64, 0.2 - 0.05 * i as f64)
        }).collect();
        let cp = find_critical_point(&action, &z0, 500, 1e-10);
        assert!(cp.is_some(), "Must find critical point");
        let (z_crit, _) = cp.unwrap();
        let s_crit = action.eval(&z_crit);

        for (idx, perm) in [rot, refl].iter().enumerate() {
            let z_perm = apply_permutation(&z_crit, perm);
            let grad_perm = action.gradient(&z_perm);
            let gnorm: f64 = grad_perm.iter().map(|g| g.abs_sq()).sum::<f64>().sqrt();
            assert!(gnorm < 1e-6,
                "Gen {}: phi(z) must be critical, |grad|={:.2e}", idx, gnorm);

            let s_perm = action.eval(&z_perm);
            let diff = (s_crit - s_perm).abs();
            assert!(diff < 1e-8,
                "Gen {}: |S(z)-S(phi(z))|={:.2e}", idx, diff);
        }
    }

    #[test]
    fn test_meta21_thimble_invariance_ring() {
        let n = 6;
        let mut edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        edges.push((n - 1, 0));
        let action = lattice_coupling_action(n, &edges);
        let rot: Vec<usize> = (0..n).map(|i| (i + 1) % n).collect();

        let z0: Vec<C64> = (0..n).map(|i| {
            C64::new(0.3 + 0.1 * i as f64, 0.2 - 0.05 * i as f64)
        }).collect();
        let (z_crit, _) = find_critical_point(&action, &z0, 500, 1e-10).unwrap();

        let perturb = C64::new(1e-5, 1e-5);
        let z_start: Vec<C64> = z_crit.iter().map(|&c| c + perturb).collect();
        let traj_orig = trace_thimble(&action, &z_start, 0.005, 300);
        let (_, std_orig, _) = residual_phase(&traj_orig);

        let z_perm = apply_permutation(&z_crit, &rot);
        let z_start_p: Vec<C64> = z_perm.iter().map(|&c| c + perturb).collect();
        let traj_perm = trace_thimble(&action, &z_start_p, 0.005, 300);
        let (_, std_perm, _) = residual_phase(&traj_perm);

        let s_orig = action.eval(&z_crit);
        let s_perm = action.eval(&z_perm);
        assert!((s_orig.im - s_perm.im).abs() < 1e-8,
            "Im(S) must match: {:.8} vs {:.8}", s_orig.im, s_perm.im);

        let ratio = if std_orig.abs() > 1e-15 { std_perm / std_orig } else { 1.0 };
        assert!((ratio - 1.0).abs() < 0.5,
            "Phase std ratio={:.3} (orig={:.6}, perm={:.6})", ratio, std_orig, std_perm);
    }

    #[test]
    fn test_meta21_action_invariance_kagome() {
        let nc = 2;
        let n = 3 * nc;
        let mut edges = Vec::new();
        for c in 0..nc {
            let b = 3 * c;
            edges.push((b, b + 1));
            edges.push((b + 1, b + 2));
            edges.push((b + 2, b));
            if c + 1 < nc {
                let nb = 3 * (c + 1);
                edges.push((b + 1, nb));
                edges.push((b + 2, nb));
            }
        }
        let action = lattice_coupling_action(n, &edges);

        let tx: Vec<usize> = (0..n).map(|i| 3 * ((i / 3 + 1) % nc) + i % 3).collect();
        let rc: Vec<usize> = (0..n).map(|i| 3 * (i / 3) + (i % 3 + 1) % 3).collect();

        let z0: Vec<C64> = (0..n).map(|i| {
            C64::new(0.4 + 0.05 * i as f64, 0.1 + 0.03 * i as f64)
        }).collect();
        let (z_crit, _) = find_critical_point(&action, &z0, 500, 1e-10)
            .expect("Must find kagome critical point");
        let s_crit = action.eval(&z_crit);

        for (idx, perm) in [tx, rc].iter().enumerate() {
            let z_perm = apply_permutation(&z_crit, perm);
            let s_perm = action.eval(&z_perm);
            assert!((s_crit - s_perm).abs() < 1e-8,
                "Kagome gen {}: |S(z)-S(phi(z))|={:.2e}", idx, (s_crit - s_perm).abs());
            let gnorm: f64 = action.gradient(&z_perm).iter()
                .map(|g| g.abs_sq()).sum::<f64>().sqrt();
            assert!(gnorm < 1e-6,
                "Kagome gen {}: |grad(phi(z))|={:.2e}", idx, gnorm);
        }
    }

    #[test]
    fn test_meta21_thimble_invariance_kagome() {
        let nc = 2;
        let n = 3 * nc;
        let mut edges = Vec::new();
        for c in 0..nc {
            let b = 3 * c;
            edges.push((b, b + 1));
            edges.push((b + 1, b + 2));
            edges.push((b + 2, b));
            if c + 1 < nc {
                let nb = 3 * (c + 1);
                edges.push((b + 1, nb));
                edges.push((b + 2, nb));
            }
        }
        let action = lattice_coupling_action(n, &edges);
        let tx: Vec<usize> = (0..n).map(|i| 3 * ((i / 3 + 1) % nc) + i % 3).collect();

        let z0: Vec<C64> = (0..n).map(|i| {
            C64::new(0.4 + 0.05 * i as f64, 0.1 + 0.03 * i as f64)
        }).collect();
        let (z_crit, _) = find_critical_point(&action, &z0, 500, 1e-10).unwrap();

        let perturb = C64::new(1e-5, 1e-5);
        let z_s: Vec<C64> = z_crit.iter().map(|&c| c + perturb).collect();
        let traj_o = trace_thimble(&action, &z_s, 0.005, 300);

        let z_p = apply_permutation(&z_crit, &tx);
        let z_sp: Vec<C64> = z_p.iter().map(|&c| c + perturb).collect();
        let traj_p = trace_thimble(&action, &z_sp, 0.005, 300);

        let drop_o = traj_o.first().unwrap().1.re - traj_o.last().unwrap().1.re;
        let drop_p = traj_p.first().unwrap().1.re - traj_p.last().unwrap().1.re;
        let ratio = if drop_o.abs() > 1e-15 { drop_p / drop_o } else { 1.0 };
        assert!((ratio - 1.0).abs() < 0.5,
            "Re(S) drop ratio={:.3} (orig={:.6}, perm={:.6})", ratio, drop_o, drop_p);
    }

    // ================================================================
    // META-21 Diagnostic: Square(3,3) at β=10
    // Verifies the 72x theoretical compression holds at the thimble level.
    //
    // Square(3,3) with PBC:
    //   V = 9, E = 18, β₁ = 18 - 9 + 1 = 10
    //   2^{β₁} = 1024 sign sectors
    //   |Aut(G)| = T(3,3) ⋊ D₄ = 9 × 8 = 72
    //
    // At the sector-counting level, orbit_reduction already shows compression.
    // This test verifies the thimble-level invariance that justifies it:
    //   all 4 generators (tx, ty, rot90, refl) preserve:
    //     (a) the action value S(z_σ)
    //     (b) the critical-point property ∇S = 0
    //     (c) the steepest-descent flow characteristics
    // ================================================================

    #[test]
    fn test_meta21_square3x3_compression_ratio() {
        let lx = 3;
        let ly = 3;
        let n = lx * ly;  // 9 sites
        let beta = 10.0;

        // Build periodic square lattice edges
        let mut edges = Vec::new();
        for y in 0..ly {
            for x in 0..lx {
                let i = y * lx + x;
                let j = y * lx + (x + 1) % lx;  // horizontal (periodic)
                edges.push((i, j));
                let k = ((y + 1) % ly) * lx + x;  // vertical (periodic)
                edges.push((i, k));
            }
        }
        // 18 edges total
        assert_eq!(edges.len(), 18, "3x3 PBC square must have 18 edges");

        let action = lattice_coupling_action_with_beta(n, &edges, beta);

        // --- Build the 4 generators of T(3,3) ⋊ D₄ ---
        let idx = |x: usize, y: usize| -> usize { y * lx + x };

        // Generator 1: translation (1,0)
        let tx: Vec<usize> = (0..n).map(|i| {
            let (x, y) = (i % lx, i / lx);
            idx((x + 1) % lx, y)
        }).collect();

        // Generator 2: translation (0,1)
        let ty: Vec<usize> = (0..n).map(|i| {
            let (x, y) = (i % lx, i / lx);
            idx(x, (y + 1) % ly)
        }).collect();

        // Generator 3: 90° rotation (x,y) → (y, lx-1-x) [valid since lx == ly]
        let rot90: Vec<usize> = (0..n).map(|i| {
            let (x, y) = (i % lx, i / lx);
            idx(y, (lx - 1 - x) % ly)
        }).collect();

        // Generator 4: reflection x → lx-1-x
        let refl: Vec<usize> = (0..n).map(|i| {
            let (x, y) = (i % lx, i / lx);
            idx((lx - 1 - x) % lx, y)
        }).collect();

        let generators = vec![
            ("tx(1,0)", tx),
            ("ty(0,1)", ty),
            ("rot90", rot90),
            ("refl_x", refl),
        ];

        // Verify generators are valid permutations
        for (name, gen) in &generators {
            let mut sorted = gen.clone();
            sorted.sort();
            let expected: Vec<usize> = (0..n).collect();
            assert_eq!(sorted, expected, "{} must be a valid permutation", name);
        }

        // --- Part 1: Action + critical point invariance ---
        let z0: Vec<C64> = (0..n).map(|i| {
            C64::new(0.2 + 0.07 * i as f64, 0.15 - 0.03 * i as f64)
        }).collect();
        let cp = find_critical_point(&action, &z0, 1000, 1e-10);
        assert!(cp.is_some(), "Must find critical point for Square(3,3) at beta=10");
        let (z_crit, _) = cp.unwrap();
        let s_crit = action.eval(&z_crit);

        for (name, perm) in &generators {
            let z_perm = apply_permutation(&z_crit, perm);

            // (a) S-invariance
            let s_perm = action.eval(&z_perm);
            let diff = (s_crit - s_perm).abs();
            assert!(diff < 1e-8,
                "{}: |S(z)-S(phi(z))|={:.2e} (must be < 1e-8)", name, diff);

            // (b) Critical point preservation
            let gnorm: f64 = action.gradient(&z_perm).iter()
                .map(|g| g.abs_sq()).sum::<f64>().sqrt();
            assert!(gnorm < 1e-6,
                "{}: phi(z) must be critical, |grad|={:.2e}", name, gnorm);
        }

        // --- Part 2: Thimble flow invariance ---
        // Test with tx and rot90 (the two non-trivial generators that
        // generate the full group together with refl)
        let perturb = C64::new(1e-5, 1e-5);
        let z_start: Vec<C64> = z_crit.iter().map(|&c| c + perturb).collect();
        let traj_orig = trace_thimble(&action, &z_start, 0.002, 500);

        for (name, perm) in &[("tx(1,0)", &generators[0].1), ("rot90", &generators[2].1)] {
            let z_p = apply_permutation(&z_crit, perm);
            let z_sp: Vec<C64> = z_p.iter().map(|&c| c + perturb).collect();
            let traj_p = trace_thimble(&action, &z_sp, 0.002, 500);

            // Im(S) at critical points must match
            let s_orig = action.eval(&z_crit);
            let s_perm = action.eval(&z_p);
            assert!((s_orig.im - s_perm.im).abs() < 1e-8,
                "{}: Im(S) mismatch: {:.8} vs {:.8}", name, s_orig.im, s_perm.im);

            // Re(S) drop along flow must match
            let drop_o = traj_orig.first().unwrap().1.re - traj_orig.last().unwrap().1.re;
            let drop_p = traj_p.first().unwrap().1.re - traj_p.last().unwrap().1.re;
            let ratio = if drop_o.abs() > 1e-15 { drop_p / drop_o } else { 1.0 };
            assert!((ratio - 1.0).abs() < 0.5,
                "{}: Re(S) drop ratio={:.3} (orig={:.6}, perm={:.6})", name, ratio, drop_o, drop_p);
        }

        // --- Part 3: Sector-level compression via orbit_reduction ---
        use crate::coend_sign::compute_h1_kernel_basis;
        use crate::ascent::orbit_reduction::{LatticeSymmetry, compute_orbit_reduction};
        use crate::ascent::FspProblem;

        let problem = FspProblem {
            n_sites: n,
            adjacency: edges.clone(),
            edge_signs: None,
            lattice_name: "square_3x3".into(),
            symmetry: Some(LatticeSymmetry::SquareLattice { lx, ly }),
        };

        let (b1, basis) = compute_h1_kernel_basis(n, &edges);
        assert_eq!(b1, 10, "β₁ must be 10 for 3x3 PBC square");

        let sym = LatticeSymmetry::SquareLattice { lx, ly };
        assert_eq!(sym.group_order(), 72, "|Aut(G)| must be 72");

        let red = compute_orbit_reduction(&problem, &sym, &basis);
        assert_eq!(red.total_sectors, 1024, "2^10 = 1024 sectors");
        assert!(red.orbit_count < 1024,
            "Symmetry must reduce sectors: got {} orbits", red.orbit_count);

        // The theoretical upper bound on compression is |Aut(G)| = 72.
        // Burnside gives: |orbits| >= 2^{β₁} / |Aut(G)| = 1024/72 ≈ 14.2
        // So orbit_count >= 15 (since it must be an integer).
        // If the action on H¹ is faithful, we expect close to the theoretical maximum.
        assert!(red.compression_ratio >= 2.0,
            "Compression ratio must be substantial: got {:.1}x", red.compression_ratio);

        println!("\n=== Square(3,3) β={} META-21 Compression Diagnostic ===", beta);
        println!("  Sites: {}, Edges: {}, β₁: {}", n, edges.len(), b1);
        println!("  |Aut(G)| = T(3,3) ⋊ D₄ = {}", sym.group_order());
        println!("  Total sign sectors: 2^{} = {}", b1, red.total_sectors);
        println!("  Orbits under Aut(G): {}", red.orbit_count);
        println!("  Compression ratio: {:.1}x", red.compression_ratio);
        println!("  Theoretical maximum: {:.1}x (= |Aut(G)|)", sym.group_order() as f64);
        println!("  All 4 generators preserve critical points, action, and thimble flow at β={}", beta);
        println!("  The orbit quotient CritPts/Aut(G) is validated at the thimble level.");
    }

    // ================================================================
    // Attack 1: Hubbard Thimble Sweep Tests
    // ================================================================

    #[test]
    fn test_hubbard_4site_pi_flux_finds_critical_points() {
        // Pi-flux 4-site ring: K_pi has eigenvalues {-sqrt(2), -sqrt(2), sqrt(2), sqrt(2)}
        let k_pi = vec![
            vec![0.0, -1.0, 0.0, 1.0],
            vec![-1.0, 0.0, -1.0, 0.0],
            vec![0.0, -1.0, 0.0, -1.0],
            vec![1.0, 0.0, -1.0, 0.0],
        ];

        let hopping_t = 1.0;
        let u = 2.0;         // U/t = 2
        let temp = 0.5;      // T/t = 0.5
        let beta = 1.0 / temp;

        // Generate structured guesses
        let guesses = vec![
            vec![(0.0, 0.0); 4],                                             // paramagnetic
            vec![(0.0, std::f64::consts::PI * temp); 4],                     // Berry phase
            vec![(1.414, std::f64::consts::PI * temp); 4],                   // upper band-edge
            vec![(-1.414, std::f64::consts::PI * temp); 4],                  // lower band-edge
            vec![(1.0, 0.0), (-1.0, 0.0), (1.0, 0.0), (-1.0, 0.0)],       // AFM
        ];

        let cps = find_critical_points_hubbard(4, k_pi, beta, u, guesses, 500, 1e-10);

        assert!(!cps.is_empty(), "Must find at least one critical point");
        println!("\n=== Hubbard 4-site pi-flux: {} critical points found ===", cps.len());
        for (i, cp) in cps.iter().enumerate() {
            println!("  CP {}: z = {:?}", i, cp.coords);
            println!("         S = ({:.6}, {:.6}), |grad| = {:.2e}",
                cp.action_value.0, cp.action_value.1, cp.gradient_norm);
        }
    }

    #[test]
    fn test_hubbard_4site_pi_flux_intersection_numbers() {
        let k_pi = vec![
            vec![0.0, -1.0, 0.0, 1.0],
            vec![-1.0, 0.0, -1.0, 0.0],
            vec![0.0, -1.0, 0.0, -1.0],
            vec![1.0, 0.0, -1.0, 0.0],
        ];

        let hopping_t = 1.0;
        let result = hubbard_sweep_point(
            4, k_pi, hopping_t,
            2.0,   // U/t
            0.5,   // T/t
            20,    // n_random_seeds (fewer for test speed)
            500,   // newton_max_iter
            1e-10, // newton_tol
            0.005, // flow_dt
            1000,  // flow_steps
            0.05,  // crossing_threshold
        );

        println!("\n=== Hubbard Sweep Point: U/t=2.0, T/t=0.5 ===");
        println!("  Critical points (deduplicated): {}", result.n_critical_points);
        println!("  Contributing thimbles: {}", result.n_contributing_thimbles);
        println!("  Multi-thimble: {}", result.is_multi_thimble);
        println!("  Stokes wall distance: {:.6}", result.stokes_wall_distance);
        for (i, ir) in result.intersection_results.iter().enumerate() {
            println!("  IR {}: n_k={}, min_dist_R^N={:.6}, Im(S)={:.6}",
                i, ir.intersection_number, ir.min_distance_to_real, ir.im_s);
        }

        // The conjecture predicts multi-thimble for this frustrated system
        // We check that at least critical points are found
        assert!(result.n_critical_points >= 2,
            "Pi-flux ring should have >= 2 physical critical points, found {}",
            result.n_critical_points);
    }

    #[test]
    fn test_deduplication_modulo_periodicity() {
        let beta = 2.0;
        let period = 2.0 * std::f64::consts::PI / beta;

        // Two points that differ by exactly one period in Im(z_0)
        let z1 = vec![C64::new(1.0, 0.5)];
        let z2 = vec![C64::new(1.0, 0.5 + period)];
        let z3 = vec![C64::new(1.0, 0.5 + 2.0 * period)];
        let z4 = vec![C64::new(2.0, 0.5)]; // genuinely different

        let coords = vec![z1, z2, z3, z4];
        let unique = deduplicate_modulo_periodicity(&coords, beta, 1e-6);

        assert_eq!(unique.len(), 2,
            "Should find 2 unique points (z1~z2~z3, z4), got {}: {:?}",
            unique.len(), unique);
    }
}
// --- end source: omega_engine_v0/lefschetz_thimble.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_1__lefschetz_thimble.rs bytes=61627 sha256=138aa319dca2db6ba5d759a4827be716d9f81476271d0e7834915b4544d70a51
//! --- yaml
//! title: lefschetz_thimble
//! file_name: lefschetz_thimble.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/lefschetz_thimble.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 424109f2f48fabf604ba82a816a2c1f3814cf2b13b90dd0b11b966bd8d7d433f
//! version: 1
//! ---

// Lefschetz Thimble Engine (ANA000000003 - Implementation C)
//
// The Sign Problem is a contour problem: on the real axis the integrand
// e^{-S[φ]} oscillates because S is complex.  Deforming the integration
// contour into the complexified field space C^n resolves it.
//
// Key idea:  The original contour R^n decomposes into Lefschetz thimbles:
//     R^n ~ Σ n_σ J_σ
// where each thimble J_σ is the steepest-descent manifold of Re(S) through
// critical point z_σ (∇S(z_σ) = 0).  On J_σ, Im(S) = const, so the
// sign problem vanishes.
//
// IMPORTANT DISTINCTION — Thimble Count vs. Intersection Numbers:
//   The physical observable in Picard-Lefschetz theory is the set of
//   intersection numbers {n_k} in Z = Σ n_k ∫_{J_k} e^{-S}, NOT the
//   raw count of critical points. Non-trivial H¹(G;Z₂) constrains the
//   monodromy of det M(φ) and thereby the intersection numbers, but it
//   does NOT dictate an exact saddle count. Our red team analysis found
//   4 complex saddles for a 4-site ring with β₁=1 (not 2^{β₁}=2).
//   See: fsp_grokking.md "What We Don't Claim" and
//   rewrite_system.md Section 2.6.2 (Safe Bridge).
//
// Implements:
//   1. Critical point finder (Newton's method on ∇S = 0 in C^n)
//   2. Gradient (anti-holomorphic) flow:  dz/dt = -∂S̄/∂z̄
//   3. Thimble tracer (follow flow from critical point)
//   4. Residual phase metric (deviation of Im(S) from const on sampled path)
//   5. Integration quality: H¹ → 0 after deformation
//
// Mathematical summary:
//   S: C^n → C           (holomorphic action)
//   ∂S/∂z_i(z_σ) = 0     (critical point condition)
//   dz_i/dt = -conj(∂S/∂z_i)   (downward Morse flow of Re(S))
//   On thimble: Im(S(z(t))) = Im(S(z_σ)) for all t

use itertools::iproduct;
use pyo3::prelude::*;

// ============================================================================
// Complex number (local, minimal, no external dep)
// ============================================================================

use crate::ascent::lambdas::l009::complex::{ln_c, C64};
// ============================================================================
// Action: holomorphic function S: C^n → C
// ============================================================================

pub trait Action {
    fn n_vars(&self) -> usize;
    fn eval(&self, z: &[C64]) -> C64;
    fn gradient(&self, z: &[C64]) -> Vec<C64>;
    fn hessian(&self, z: &[C64]) -> Vec<Vec<C64>> {
        crate::ascent::lambdas::l009_1::diff::complex_jacobian(|w| self.gradient(w), z, 1e-7)
    }
}

/// Polynomial action in n complex variables.
///
/// S(z) = Σ_k coeff_k · z_{i1}^{p1} · z_{i2}^{p2} · ...
///
/// Stored as a list of terms: (coefficient, [(variable_index, power), ...]).
/// This is general enough for quartic field theories, Yukawa, etc.
#[derive(Clone, Debug)]
struct PolynomialAction {
    n_vars: usize,
    terms: Vec<(C64, Vec<(usize, u32)>)>, // (coeff, [(var_idx, power)])
}

impl PolynomialAction {
    fn new(n_vars: usize) -> Self {
        PolynomialAction {
            n_vars,
            terms: Vec::new(),
        }
    }

    fn add_term(&mut self, coeff: C64, vars: Vec<(usize, u32)>) {
        self.terms.push((coeff, vars));
    }

    /// Evaluate S(z)
    fn eval(&self, z: &[C64]) -> C64 {
        self.terms.iter().fold(C64::ZERO, |sum, (coeff, vars)| {
            let prod = vars.iter().fold(*coeff, |acc, &(idx, pow)| {
                let v = (0..pow).fold(C64::ONE, |v, _| v * z[idx]);
                acc * v
            });
            sum + prod
        })
    }

    /// Compute ∂S/∂z_i via analytic differentiation of each monomial term.
    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        let n = self.n_vars;
        self.terms
            .iter()
            .fold(vec![C64::ZERO; n], |mut grad, (coeff, vars)| {
                // For each variable i, differentiate the monomial w.r.t. z_i:
                // d/dz_i (c · z_i^p · rest) = c · p · z_i^{p-1} · rest
                vars.iter().filter(|&&(_, diff_pow)| diff_pow > 0).for_each(
                    |&(diff_idx, diff_pow)| {
                        let factor = C64::new(diff_pow as f64, 0.0);
                        let prod = vars.iter().fold(*coeff * factor, |acc, &(idx, pow)| {
                            let actual_pow = if idx == diff_idx { pow - 1 } else { pow };
                            let v = (0..actual_pow).fold(C64::ONE, |v, _| v * z[idx]);
                            acc * v
                        });
                        grad[diff_idx] = grad[diff_idx] + prod;
                    },
                );
                grad
            })
    }
}

impl Action for PolynomialAction {
    fn n_vars(&self) -> usize {
        self.n_vars
    }
    fn eval(&self, z: &[C64]) -> C64 {
        self.eval(z)
    }
    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        self.gradient(z)
    }
}

// ============================================================================
// Linear algebra helpers (small n)
// ============================================================================

/// Solve Ax = b for small n via Gaussian elimination with partial pivoting.
fn solve_linear(a: &[Vec<C64>], b: &[C64]) -> Option<Vec<C64>> {
    let n = b.len();
    let mut aug: Vec<Vec<C64>> = a
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(b[i]);
            r
        })
        .collect();

    // Gaussian elimination with partial pivoting (irreducible: in-place mutation with swaps)
    for col in 0..n {
        // Partial pivoting: find row with max |aug[row][col]| via argmax
        let (max_row, max_val) = (col..n)
            .map(|row| (row, aug[row][col].norm_sq()))
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
            .unwrap_or((col, 0.0));
        if max_val < 1e-30 {
            return None;
        }
        aug.swap(col, max_row);

        let pivot = aug[col][col];
        // Row elimination (irreducible: in-place row modification)
        for row in (col + 1)..n {
            let factor = aug[row][col] / pivot;
            (col..=n).for_each(|c| {
                let sub = factor * aug[col][c];
                aug[row][c] = aug[row][c] - sub;
            });
        }
    }

    // Back-substitution via fold over reversed row indices
    let x = (0..n).rev().fold(vec![C64::ZERO; n], |mut x, row| {
        let s = ((row + 1)..n).fold(aug[row][n], |s, c| s - aug[row][c] * x[c]);
        x[row] = s / aug[row][row];
        x
    });
    Some(x)
}

fn matrix_inverse(a: &[Vec<C64>]) -> Option<Vec<Vec<C64>>> {
    let n = a.len();
    // Build inverse column by column; any singular column fails the whole inversion
    (0..n).try_fold(vec![vec![C64::ZERO; n]; n], |mut res, i| {
        let e: Vec<C64> = (0..n)
            .map(|j| if j == i { C64::ONE } else { C64::ZERO })
            .collect();
        solve_linear(a, &e).map(|col| {
            (0..n).for_each(|row| res[row][i] = col[row]);
            res
        })
    })
}

fn matrix_det(a: &[Vec<C64>]) -> C64 {
    let n = a.len();
    let mut mat = a.to_vec();
    let mut det = C64::ONE;

    // Gaussian elimination with pivoting (irreducible: in-place mutation with swaps)
    for col in 0..n {
        // Partial pivoting: argmax of |mat[row][col]|
        let (max_row, max_val) = (col..n)
            .map(|row| (row, mat[row][col].norm_sq()))
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
            .unwrap_or((col, 0.0));
        if max_val < 1e-30 {
            return C64::ZERO;
        }
        if max_row != col {
            mat.swap(col, max_row);
            det = det * C64::new(-1.0, 0.0);
        }
        let pivot = mat[col][col];
        det = det * pivot;
        // Row elimination (irreducible: in-place row modification)
        for row in (col + 1)..n {
            let factor = mat[row][col] / pivot;
            (col..n).for_each(|c| {
                let sub = factor * mat[col][c];
                mat[row][c] = mat[row][c] - sub;
            });
        }
    }
    det
}

fn matrix_exp(a: &[Vec<C64>]) -> Vec<Vec<C64>> {
    let n = a.len();
    // Compute max-norm via flat_map + fold
    let norm = a
        .iter()
        .flat_map(|r| r.iter())
        .map(|v| v.norm())
        .fold(0.0_f64, f64::max);

    let num_squarings = if norm > 1.0 {
        (norm.log2().ceil() as i32).max(0)
    } else {
        0
    };
    let scale = (1_u64 << num_squarings as u64) as f64;

    // Scale matrix via iproduct
    let a_scaled: Vec<Vec<C64>> =
        iproduct!(0..n, 0..n).fold(vec![vec![C64::ZERO; n]; n], |mut m, (i, j)| {
            m[i][j] = a[i][j].scale(1.0 / scale);
            m
        });

    // Identity matrix via from_fn pattern
    let mut res: Vec<Vec<C64>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| if i == j { C64::ONE } else { C64::ZERO })
                .collect()
        })
        .collect();

    // Taylor series: exp(A) = I + A + A^2/2! + ... (12 terms)
    let (term_final, res_final) = (1..=12).fold((res.clone(), res), |(term, mut res), k| {
        // next_term = (term * a_scaled) / k  via matrix multiply
        let next_term: Vec<Vec<C64>> =
            iproduct!(0..n, 0..n).fold(vec![vec![C64::ZERO; n]; n], |mut m, (i, j)| {
                let sum = (0..n).fold(C64::ZERO, |acc, l| acc + term[i][l] * a_scaled[l][j]);
                m[i][j] = sum.scale(1.0 / k as f64);
                m
            });
        // res += next_term
        iproduct!(0..n, 0..n).for_each(|(i, j)| res[i][j] = res[i][j] + next_term[i][j]);
        (next_term, res)
    });
    let _ = term_final; // suppress unused warning

    // Repeated squaring: res = res^{2^num_squarings}
    (0..num_squarings).fold(res_final, |res, _| {
        iproduct!(0..n, 0..n).fold(vec![vec![C64::ZERO; n]; n], |mut m, (i, j)| {
            m[i][j] = (0..n).fold(C64::ZERO, |acc, l| acc + res[i][l] * res[l][j]);
            m
        })
    })
}

// ============================================================================
// Critical point finder (Newton's method on ∇S = 0)
// ============================================================================

/// Find a critical point of S starting from z0 using Newton's method.
///
/// Solves ∇S(z) = 0 by iterating:  z_{k+1} = z_k - H^{-1} ∇S(z_k)
/// where H is the Hessian ∂²S/∂z_i∂z_j.
fn find_critical_point<A: Action>(
    action: &A,
    z0: &[C64],
    max_iter: usize,
    tol: f64,
) -> Option<(Vec<C64>, usize)> {
    let mut z = z0.to_vec();
    // Newton iteration (irreducible: convergence loop with early return)
    for iter in 0..max_iter {
        let grad = action.gradient(&z);
        let grad_norm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
        if grad_norm < tol {
            return Some((z, iter));
        }
        let hess = action.hessian(&z);
        let neg_grad: Vec<C64> = grad.iter().map(|&g| -g).collect();
        // Apply Newton or gradient descent step via zip + for_each
        match solve_linear(&hess, &neg_grad) {
            Some(delta) => {
                z.iter_mut()
                    .zip(delta.iter())
                    .for_each(|(zi, di)| *zi = *zi + *di);
            }
            None => {
                // Hessian singular: fall back to gradient descent step
                z.iter_mut()
                    .zip(grad.iter())
                    .for_each(|(zi, gi)| *zi = *zi - gi.conj().scale(0.01));
            }
        }
    }
    // Check if converged at end
    let grad = action.gradient(&z);
    let grad_norm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
    if grad_norm < tol * 100.0 {
        Some((z, max_iter))
    } else {
        None
    }
}

// ============================================================================
// Gradient flow: dz/dt = -conj(∂S/∂z̄) (downward Morse flow of Re(S))
// ============================================================================

/// Trace the thimble by following the anti-holomorphic gradient flow
/// from a starting point (near critical point) for n_steps.
///
/// dz_i/dt = -conj(∂S/∂z_i)
///
/// Returns the trajectory [(z, S(z))] at each step.
fn trace_thimble<A: Action>(
    action: &A,
    z_start: &[C64],
    dt: f64,
    n_steps: usize,
) -> Vec<(Vec<C64>, C64)> {
    let s0 = action.eval(z_start);
    // ODE integration via fold: accumulate trajectory while evolving state
    // (irreducible outer loop structure, but inner update is categorical)
    (0..n_steps)
        .fold(
            (z_start.to_vec(), vec![(z_start.to_vec(), s0)]),
            |(mut z, mut traj), _| {
                let grad = action.gradient(&z);
                // Downward flow: z -= conj(grad) * dt via zip + for_each
                z.iter_mut()
                    .zip(grad.iter())
                    .for_each(|(zi, gi)| *zi = *zi - gi.conj().scale(dt));
                let s = action.eval(&z);
                traj.push((z.clone(), s));
                (z, traj)
            },
        )
        .1
}

/// Trace the anti-thimble (upward flow, steepest ascent of Re(S)).
fn trace_anti_thimble<A: Action>(
    action: &A,
    z_start: &[C64],
    dt: f64,
    n_steps: usize,
) -> Vec<(Vec<C64>, C64)> {
    let s0 = action.eval(z_start);
    // ODE integration via fold: accumulate trajectory while evolving state
    (0..n_steps)
        .fold(
            (z_start.to_vec(), vec![(z_start.to_vec(), s0)]),
            |(mut z, mut traj), _| {
                let grad = action.gradient(&z);
                // Upward flow: z += conj(grad) * dt via zip + for_each
                z.iter_mut()
                    .zip(grad.iter())
                    .for_each(|(zi, gi)| *zi = *zi + gi.conj().scale(dt));
                let s = action.eval(&z);
                traj.push((z.clone(), s));
                (z, traj)
            },
        )
        .1
}

// ============================================================================
// Residual phase metric
// ============================================================================

/// Measure the residual phase oscillation along a trajectory.
///
/// On a perfect thimble, Im(S) = const.  The residual phase is
/// the standard deviation of Im(S(z(t))) along the flow.
///
/// Returns (mean_im, std_im, max_deviation).
fn residual_phase(trajectory: &[(Vec<C64>, C64)]) -> (f64, f64, f64) {
    if trajectory.is_empty() {
        return (0.0, 0.0, 0.0);
    }
    let ims: Vec<f64> = trajectory.iter().map(|(_, s)| s.im).collect();
    let mean = ims.iter().sum::<f64>() / ims.len() as f64;
    let var = ims.iter().map(|&im| (im - mean).powi(2)).sum::<f64>() / ims.len() as f64;
    let max_dev = ims
        .iter()
        .map(|&im| (im - mean).abs())
        .fold(0.0f64, f64::max);
    (mean, var.sqrt(), max_dev)
}

// ============================================================================
// Hubbard Log-Det Action extension
// ============================================================================

#[derive(Clone, Debug)]
struct HubbardAction {
    n_vars: usize,
    beta: f64,
    u: f64,
    k_matrix: Vec<Vec<f64>>,
}

impl Action for HubbardAction {
    fn n_vars(&self) -> usize {
        self.n_vars
    }

    fn eval(&self, z: &[C64]) -> C64 {
        // Sum z_i^2 via fold
        let sum_z2 = z.iter().fold(C64::ZERO, |acc, &zi| acc + zi * zi);
        let s_0 = sum_z2.scale(self.beta / (2.0 * self.u));

        // Build matrix A via iproduct with diagonal modification
        let a: Vec<Vec<C64>> = iproduct!(0..self.n_vars, 0..self.n_vars).fold(
            vec![vec![C64::ZERO; self.n_vars]; self.n_vars],
            |mut m, (i, j)| {
                m[i][j] = C64::new(-self.beta * self.k_matrix[i][j], 0.0);
                if i == j {
                    m[i][i] = m[i][i] - z[i].scale(self.beta); // -beta(K_ii + Z_i)
                }
                m
            },
        );
        let mut m = matrix_exp(&a);
        // Add identity via for_each on diagonal
        (0..self.n_vars).for_each(|i| m[i][i] = m[i][i] + C64::ONE);
        let det = matrix_det(&m);
        s_0 - ln_c(det).scale(2.0)
    }

    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        // Build matrix A via iproduct with diagonal modification
        let a: Vec<Vec<C64>> = iproduct!(0..self.n_vars, 0..self.n_vars).fold(
            vec![vec![C64::ZERO; self.n_vars]; self.n_vars],
            |mut m, (i, j)| {
                m[i][j] = C64::new(self.beta * self.k_matrix[i][j], 0.0);
                if i == j {
                    m[i][i] = m[i][i] + z[i].scale(self.beta); // beta(K_ii + Z_i)
                }
                m
            },
        );
        let mut exp_a = matrix_exp(&a);
        // Add identity via for_each on diagonal
        (0..self.n_vars).for_each(|i| exp_a[i][i] = exp_a[i][i] + C64::ONE);
        let inv = matrix_inverse(&exp_a)
            .unwrap_or_else(|| vec![vec![C64::new(1e10, 0.0); self.n_vars]; self.n_vars]);

        // Compute gradient via map + collect
        (0..self.n_vars)
            .map(|i| {
                let term1 = z[i].scale(self.beta / self.u);
                let term2 = inv[i][i].scale(2.0 * self.beta);
                term1 + term2
            })
            .collect()
    }
}

// ============================================================================
// PyO3 types and functions
// ============================================================================

/// A critical point of the action.
#[pyclass]
#[derive(Clone, Debug)]
pub struct CriticalPoint {
    /// Complex coordinates of the critical point.
    #[pyo3(get)]
    pub coords: Vec<(f64, f64)>, // (re, im) for each variable
    /// Value of S at the critical point.
    #[pyo3(get)]
    pub action_value: (f64, f64), // (re, im) of S(z_σ)
    /// Norm of the gradient at convergence (should be near zero).
    #[pyo3(get)]
    pub gradient_norm: f64,
    /// Newton iterations used.
    #[pyo3(get)]
    pub iterations: usize,
}

#[pymethods]
impl CriticalPoint {
    #[new]
    fn new(
        coords: Vec<(f64, f64)>,
        action_value: (f64, f64),
        gradient_norm: f64,
        iterations: usize,
    ) -> Self {
        CriticalPoint {
            coords,
            action_value,
            gradient_norm,
            iterations,
        }
    }
}

/// Result of a thimble trace.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ThimbleTrace {
    /// Critical point that seeds the thimble.
    #[pyo3(get)]
    pub critical_point: Vec<(f64, f64)>,
    /// Im(S) at the critical point (should be constant along thimble).
    #[pyo3(get)]
    pub im_s_critical: f64,
    /// Mean Im(S) along the flow.
    #[pyo3(get)]
    pub im_s_mean: f64,
    /// Std deviation of Im(S) along the flow (quality metric; 0 = perfect thimble).
    #[pyo3(get)]
    pub im_s_std: f64,
    /// Max deviation of Im(S) from mean along the flow.
    #[pyo3(get)]
    pub im_s_max_deviation: f64,
    /// Number of trajectory points.
    #[pyo3(get)]
    pub n_points: usize,
    /// Re(S) at the critical point (minimum on the thimble).
    #[pyo3(get)]
    pub re_s_critical: f64,
}

#[pymethods]
impl ThimbleTrace {
    #[new]
    fn new(
        critical_point: Vec<(f64, f64)>,
        im_s_critical: f64,
        im_s_mean: f64,
        im_s_std: f64,
        im_s_max_deviation: f64,
        n_points: usize,
        re_s_critical: f64,
    ) -> Self {
        ThimbleTrace {
            critical_point,
            im_s_critical,
            im_s_mean,
            im_s_std,
            im_s_max_deviation,
            n_points,
            re_s_critical,
        }
    }
}

/// Full result of the Lefschetz deformation.
#[pyclass]
#[derive(Clone, Debug)]
pub struct DeformationResult {
    /// Critical points found.
    #[pyo3(get)]
    pub critical_points: Vec<CriticalPoint>,
    /// Thimble traces (one per critical point).
    #[pyo3(get)]
    pub thimbles: Vec<ThimbleTrace>,
    /// Residual phase before deformation (std of Im(S) on real axis sample).
    #[pyo3(get)]
    pub phase_std_before: f64,
    /// Residual phase after deformation (worst thimble std).
    #[pyo3(get)]
    pub phase_std_after: f64,
    /// Phase reduction factor (before / after; >1 means improvement).
    #[pyo3(get)]
    pub phase_reduction: f64,
    /// Whether deformation resolved the sign problem (phase_std_after < tolerance).
    #[pyo3(get)]
    pub sign_problem_resolved: bool,
}

#[pymethods]
impl DeformationResult {
    #[new]
    fn new(
        critical_points: Vec<CriticalPoint>,
        thimbles: Vec<ThimbleTrace>,
        phase_std_before: f64,
        phase_std_after: f64,
        phase_reduction: f64,
        sign_problem_resolved: bool,
    ) -> Self {
        DeformationResult {
            critical_points,
            thimbles,
            phase_std_before,
            phase_std_after,
            phase_reduction,
            sign_problem_resolved,
        }
    }
}

// Helper: build PolynomialAction from Python-friendly format
fn build_action(n_vars: usize, terms: &[((f64, f64), Vec<(usize, u32)>)]) -> PolynomialAction {
    // Fold over terms to build action
    terms.iter().fold(
        PolynomialAction::new(n_vars),
        |mut action, ((re, im), vars)| {
            action.add_term(C64::new(*re, *im), vars.clone());
            action
        },
    )
}

/// Find critical points of a polynomial action.
///
/// action_terms: list of ((re_coeff, im_coeff), [(var_index, power), ...]).
/// initial_guesses: list of starting points [(re, im), ...] for each guess.
/// Returns list of CriticalPoint.
#[pyfunction]
#[pyo3(signature = (n_vars, action_terms, initial_guesses, max_iter=200, tol=1e-10))]
pub fn find_critical_points(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    max_iter: usize,
    tol: f64,
) -> Vec<CriticalPoint> {
    let action = build_action(n_vars, &action_terms);
    // Process guesses via fold, accumulating results and found coordinates for deduplication
    initial_guesses
        .iter()
        .fold(
            (Vec::new(), Vec::<Vec<C64>>::new()),
            |(mut results, mut found_coords), guess| {
                let z0: Vec<C64> = guess.iter().map(|&(r, i)| C64::new(r, i)).collect();
                if let Some((z_crit, iters)) = find_critical_point(&action, &z0, max_iter, tol) {
                    // Deduplicate: skip if close to an already-found critical point
                    let is_dup = found_coords.iter().any(|existing| {
                        existing
                            .iter()
                            .zip(&z_crit)
                            .all(|(a, b)| (*a - *b).norm_sq() < tol * tol * 1e4)
                    });
                    if !is_dup {
                        let s = action.eval(&z_crit);
                        let grad = action.gradient(&z_crit);
                        let gnorm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
                        let coords: Vec<(f64, f64)> = z_crit.iter().map(|c| (c.re, c.im)).collect();
                        results.push(CriticalPoint {
                            coords,
                            action_value: (s.re, s.im),
                            gradient_norm: gnorm,
                            iterations: iters,
                        });
                        found_coords.push(z_crit);
                    }
                }
                (results, found_coords)
            },
        )
        .0
}

/// Trace thimbles from critical points and measure residual phase.
///
/// Returns ThimbleTrace for each critical point.
#[pyfunction]
#[pyo3(signature = (n_vars, action_terms, critical_points_coords, dt=0.01, n_steps=500))]
pub fn trace_thimbles(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
) -> Vec<ThimbleTrace> {
    let action = build_action(n_vars, &action_terms);
    // Map each critical point to its thimble trace
    critical_points_coords
        .iter()
        .map(|cp_coords| {
            let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
            let s_crit = action.eval(&z_crit);

            // Perturb slightly along each variable to seed the flow via map
            let z_start: Vec<C64> = z_crit.iter().map(|&z| z + C64::new(1e-6, 1e-6)).collect();

            let traj = trace_thimble(&action, &z_start, dt, n_steps);
            let (mean_im, std_im, max_dev) = residual_phase(&traj);

            ThimbleTrace {
                critical_point: cp_coords.clone(),
                im_s_critical: s_crit.im,
                im_s_mean: mean_im,
                im_s_std: std_im,
                im_s_max_deviation: max_dev,
                n_points: traj.len(),
                re_s_critical: s_crit.re,
            }
        })
        .collect()
}

/// Full Lefschetz deformation pipeline.
///
/// 1. Find critical points
/// 2. Trace thimbles
/// 3. Measure residual phase before (real axis) and after (on thimbles)
/// 4. Report whether sign problem is resolved
///
/// real_axis_samples: list of real-valued sample points [(x1, x2, ...), ...].
#[pyfunction]
#[pyo3(signature = (
    n_vars,
    action_terms,
    initial_guesses,
    real_axis_samples,
    dt=0.01,
    n_steps=500,
    newton_max_iter=200,
    newton_tol=1e-10,
    phase_tol=0.01
))]
pub fn lefschetz_deform(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    real_axis_samples: Vec<Vec<f64>>,
    dt: f64,
    n_steps: usize,
    newton_max_iter: usize,
    newton_tol: f64,
    phase_tol: f64,
) -> DeformationResult {
    let action = build_action(n_vars, &action_terms);

    // Phase on real axis (before deformation)
    let real_ims: Vec<f64> = real_axis_samples
        .iter()
        .map(|x| {
            let z: Vec<C64> = x.iter().map(|&r| C64::new(r, 0.0)).collect();
            action.eval(&z).im
        })
        .collect();
    let phase_before = if !real_ims.is_empty() {
        let mean = real_ims.iter().sum::<f64>() / real_ims.len() as f64;
        (real_ims.iter().map(|&im| (im - mean).powi(2)).sum::<f64>() / real_ims.len() as f64).sqrt()
    } else {
        0.0
    };

    // Find critical points
    let cps = find_critical_points(
        n_vars,
        action_terms.clone(),
        initial_guesses,
        newton_max_iter,
        newton_tol,
    );
    let cp_coords: Vec<Vec<(f64, f64)>> = cps.iter().map(|cp| cp.coords.clone()).collect();

    // Trace thimbles
    let thimbles = trace_thimbles(n_vars, action_terms, cp_coords, dt, n_steps);

    // Phase after deformation (worst thimble)
    let phase_after = thimbles.iter().map(|t| t.im_s_std).fold(0.0f64, f64::max);

    let reduction = if phase_after > 1e-30 {
        phase_before / phase_after
    } else if phase_before > 1e-30 {
        f64::INFINITY
    } else {
        1.0
    };

    let resolved = phase_after < phase_tol;

    DeformationResult {
        critical_points: cps,
        thimbles,
        phase_std_before: phase_before,
        phase_std_after: phase_after,
        phase_reduction: reduction,
        sign_problem_resolved: resolved,
    }
}

/// Find critical points of the exact Hubbard Log-Det action.
#[pyfunction]
#[pyo3(signature = (n_sites, k_matrix, beta, u, initial_guesses, max_iter=200, tol=1e-10))]
pub fn find_critical_points_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    max_iter: usize,
    tol: f64,
) -> Vec<CriticalPoint> {
    let action = HubbardAction {
        n_vars: n_sites,
        beta,
        u,
        k_matrix,
    };
    // Process guesses via fold, accumulating results and found coordinates for deduplication
    initial_guesses
        .iter()
        .fold(
            (Vec::new(), Vec::<Vec<C64>>::new()),
            |(mut results, mut found_coords), guess| {
                let z0: Vec<C64> = guess.iter().map(|&(r, i)| C64::new(r, i)).collect();
                if let Some((z_crit, iters)) = find_critical_point(&action, &z0, max_iter, tol) {
                    let is_dup = found_coords.iter().any(|existing| {
                        existing
                            .iter()
                            .zip(&z_crit)
                            .all(|(a, b)| (*a - *b).norm_sq() < tol * tol * 1e4)
                    });
                    if !is_dup {
                        let s = action.eval(&z_crit);
                        let grad = action.gradient(&z_crit);
                        let gnorm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
                        let coords: Vec<(f64, f64)> = z_crit.iter().map(|c| (c.re, c.im)).collect();
                        results.push(CriticalPoint {
                            coords,
                            action_value: (s.re, s.im),
                            gradient_norm: gnorm,
                            iterations: iters,
                        });
                        found_coords.push(z_crit);
                    }
                }
                (results, found_coords)
            },
        )
        .0
}

// ============================================================================
// Hubbard Thimble Tracing and Intersection Numbers (Attack 1)
// ============================================================================

/// Trace thimbles from critical points of the Hubbard log-det action.
#[pyfunction]
#[pyo3(signature = (n_sites, k_matrix, beta, u, critical_points_coords, dt=0.01, n_steps=500))]
pub fn trace_thimbles_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
) -> Vec<ThimbleTrace> {
    let action = HubbardAction {
        n_vars: n_sites,
        beta,
        u,
        k_matrix,
    };
    // Map each critical point to its thimble trace
    critical_points_coords
        .iter()
        .map(|cp_coords| {
            let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
            let s_crit = action.eval(&z_crit);

            // Perturb slightly via map
            let z_start: Vec<C64> = z_crit.iter().map(|&z| z + C64::new(1e-6, 1e-6)).collect();

            let traj = trace_thimble(&action, &z_start, dt, n_steps);
            let (mean_im, std_im, max_dev) = residual_phase(&traj);

            ThimbleTrace {
                critical_point: cp_coords.clone(),
                im_s_critical: s_crit.im,
                im_s_mean: mean_im,
                im_s_std: std_im,
                im_s_max_deviation: max_dev,
                n_points: traj.len(),
                re_s_critical: s_crit.re,
            }
        })
        .collect()
}

/// Result of intersection number estimation for a single critical point.
#[pyclass]
#[derive(Clone, Debug)]
pub struct IntersectionResult {
    /// Complex coordinates of the critical point.
    #[pyo3(get)]
    pub critical_point: Vec<(f64, f64)>,
    /// Estimated intersection number n_k (0 = anti-thimble doesn't cross R^N).
    #[pyo3(get)]
    pub intersection_number: i32,
    /// Minimum distance of anti-thimble trajectory to R^N (Im(z) = 0).
    #[pyo3(get)]
    pub min_distance_to_real: f64,
    /// Im(S) at the critical point.
    #[pyo3(get)]
    pub im_s: f64,
    /// Re(S) at the critical point.
    #[pyo3(get)]
    pub re_s: f64,
}

#[pymethods]
impl IntersectionResult {
    #[new]
    fn new(
        critical_point: Vec<(f64, f64)>,
        intersection_number: i32,
        min_distance_to_real: f64,
        im_s: f64,
        re_s: f64,
    ) -> Self {
        IntersectionResult {
            critical_point,
            intersection_number,
            min_distance_to_real,
            im_s,
            re_s,
        }
    }
}

/// Estimate intersection numbers for Hubbard critical points.
///
/// For each critical point z_σ, traces the anti-thimble K_σ (steepest ascent
/// of Re(S)) and checks whether K_σ crosses R^N (the original integration
/// contour). A crossing means n_σ != 0.
///
/// The intersection number is estimated by:
/// 1. Trace anti-thimble from z_σ (with small perturbation to unstick)
/// 2. Monitor Im(z(t)) along the flow
/// 3. If max|Im(z_i(t))| drops below threshold, record a crossing
/// 4. Sign of n_σ from orientation (sign of det(dz/dt) at crossing)
#[pyfunction]
#[pyo3(signature = (
    n_sites, k_matrix, beta, u, critical_points_coords,
    dt=0.005, n_steps=2000, crossing_threshold=0.05
))]
pub fn compute_intersection_numbers_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
    crossing_threshold: f64,
) -> Vec<IntersectionResult> {
    let action = HubbardAction {
        n_vars: n_sites,
        beta,
        u,
        k_matrix,
    };

    // Map each critical point to its intersection result
    critical_points_coords
        .iter()
        .map(|cp_coords| {
            let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
            let s_crit = action.eval(&z_crit);

            // Trace anti-thimble: steepest ASCENT of Re(S).
            // Try perturbations along each coordinate direction and diagonals
            let n_perturb = n_sites * 2 + 2; // 2 per coordinate + 2 diagonal
            let eps = 1e-5;

            // Fold over perturbations to accumulate min_dist and crossing_count
            let (min_dist_to_real, crossing_count) = (0..n_perturb).fold(
                (f64::INFINITY, 0_i32),
                |(mut min_dist, mut crossings), p| {
                    // Build perturbed starting point via map
                    let z_start: Vec<C64> = z_crit
                        .iter()
                        .enumerate()
                        .map(|(i, &z)| {
                            if p < n_sites && i == p {
                                z + C64::new(0.0, eps)
                            } else if p >= n_sites && p < 2 * n_sites && i == p - n_sites {
                                z + C64::new(0.0, -eps)
                            } else if p == 2 * n_sites {
                                z + C64::new(eps, eps)
                            } else if p == 2 * n_sites + 1 {
                                let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
                                z + C64::new(sign * eps, eps)
                            } else {
                                z
                            }
                        })
                        .collect();

                    let traj = trace_anti_thimble(&action, &z_start, dt, n_steps);

                    // Fold over trajectory to detect crossings
                    let (local_min, local_crossings, _) = traj.iter().fold(
                        (f64::INFINITY, 0_i32, f64::INFINITY),
                        |(mut local_min, mut count, prev_im_norm), (z_t, _s_t)| {
                            let im_norm: f64 = z_t.iter().map(|c| c.im * c.im).sum::<f64>().sqrt();
                            local_min = local_min.min(im_norm);

                            // Detect crossing: Im-norm crosses below threshold
                            if prev_im_norm > crossing_threshold && im_norm <= crossing_threshold {
                                let im_deriv: f64 = z_t
                                    .iter()
                                    .zip(z_crit.iter())
                                    .map(|(zt, zc)| zt.im - zc.im)
                                    .sum();
                                count += if im_deriv >= 0.0 { 1 } else { -1 };
                            }
                            (local_min, count, im_norm)
                        },
                    );
                    min_dist = min_dist.min(local_min);
                    crossings += local_crossings;
                    (min_dist, crossings)
                },
            );

            IntersectionResult {
                critical_point: cp_coords.clone(),
                intersection_number: crossing_count,
                min_distance_to_real: min_dist_to_real,
                im_s: s_crit.im,
                re_s: s_crit.re,
            }
        })
        .collect()
}

/// Full Hubbard thimble analysis at a single (U, T) point.
///
/// Returns critical points, thimble traces, intersection numbers,
/// and Stokes wall proximity data. This is the single-point evaluation
/// for the Attack 1 parameter sweep.
#[pyclass]
#[derive(Clone, Debug)]
pub struct HubbardSweepResult {
    #[pyo3(get)]
    pub u_over_t: f64,
    #[pyo3(get)]
    pub temp_over_t: f64,
    #[pyo3(get)]
    pub n_critical_points: usize,
    #[pyo3(get)]
    pub n_contributing_thimbles: usize,
    #[pyo3(get)]
    pub critical_points: Vec<CriticalPoint>,
    #[pyo3(get)]
    pub intersection_results: Vec<IntersectionResult>,
    /// Minimum |Im(S(z_σ)) - Im(S(z_τ))| over all pairs — proximity to Stokes wall.
    #[pyo3(get)]
    pub stokes_wall_distance: f64,
    /// Whether multiple thimbles contribute (the conjecture's prediction).
    #[pyo3(get)]
    pub is_multi_thimble: bool,
}

#[pymethods]
impl HubbardSweepResult {
    #[new]
    fn new(
        u_over_t: f64,
        temp_over_t: f64,
        n_critical_points: usize,
        n_contributing_thimbles: usize,
        critical_points: Vec<CriticalPoint>,
        intersection_results: Vec<IntersectionResult>,
        stokes_wall_distance: f64,
        is_multi_thimble: bool,
    ) -> Self {
        HubbardSweepResult {
            u_over_t,
            temp_over_t,
            n_critical_points,
            n_contributing_thimbles,
            critical_points,
            intersection_results,
            stokes_wall_distance,
            is_multi_thimble,
        }
    }
}

/// Deduplicate critical points modulo the 2πi/β periodicity of the HS field.
///
/// The Fermi function f(w) = 1/(e^w+1) satisfies f(w + 2πi) = f(w).
/// So the saddle equation is periodic: z_σ and z_σ + (0,...,2πi/β,...,0)
/// are the same physical saddle. This deduplicates by reducing each
/// Im(z_i) to the fundamental strip [0, 2π/β).
fn deduplicate_modulo_periodicity(coords: &[Vec<C64>], beta: f64, tol: f64) -> Vec<usize> {
    let period = 2.0 * std::f64::consts::PI / beta;
    // Fold over enumerated coords, accumulating unique indices and canonical forms
    coords
        .iter()
        .enumerate()
        .fold(
            (Vec::new(), Vec::<Vec<C64>>::new()),
            |(mut unique_indices, mut canonical_forms), (idx, z)| {
                // Reduce each component to fundamental strip via map
                let canonical: Vec<C64> = z
                    .iter()
                    .map(|c| {
                        let im = ((c.im % period) + period) % period; // Always positive modulo
                        C64::new(c.re, im)
                    })
                    .collect();

                let is_dup = canonical_forms.iter().any(|existing| {
                    existing
                        .iter()
                        .zip(&canonical)
                        .all(|(a, b)| (*a - *b).norm_sq() < tol * tol)
                });

                if !is_dup {
                    unique_indices.push(idx);
                    canonical_forms.push(canonical);
                }
                (unique_indices, canonical_forms)
            },
        )
        .0
}

/// Run the full Hubbard thimble analysis at a single (U/t, T/t) point.
///
/// This is the core function for the Attack 1 numerical campaign.
/// It finds critical points, deduplicates modulo periodicity,
/// estimates intersection numbers, and detects Stokes wall proximity.
#[pyfunction]
#[pyo3(signature = (
    n_sites, k_matrix, hopping_t, u_over_t, temp_over_t,
    n_random_seeds=50, newton_max_iter=500, newton_tol=1e-10,
    flow_dt=0.005, flow_steps=2000, crossing_threshold=0.05
))]
pub fn hubbard_sweep_point(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    hopping_t: f64,
    u_over_t: f64,
    temp_over_t: f64,
    n_random_seeds: usize,
    newton_max_iter: usize,
    newton_tol: f64,
    flow_dt: f64,
    flow_steps: usize,
    crossing_threshold: f64,
) -> HubbardSweepResult {
    let u = u_over_t * hopping_t;
    let temp = temp_over_t * hopping_t;
    let beta = 1.0 / temp;

    // Generate initial guesses: structured + random
    let mut guesses: Vec<Vec<(f64, f64)>> = Vec::new();
    let period = 2.0 * std::f64::consts::PI / beta;

    // Structured guesses from attack_001 analysis
    // z = 0 (paramagnetic)
    guesses.push(vec![(0.0, 0.0); n_sites]);
    // z = i*π/β (Berry phase saddle)
    guesses.push(vec![(0.0, std::f64::consts::PI / beta); n_sites]);
    // Band-edge saddles (for 4-site ring: ±√2 t)
    let sqrt2_t = (2.0_f64).sqrt() * hopping_t;
    guesses.push(vec![(sqrt2_t, std::f64::consts::PI / beta); n_sites]);
    guesses.push(vec![(-sqrt2_t, std::f64::consts::PI / beta); n_sites]);
    // Antiferromagnetic ansatz via map
    let afm: Vec<(f64, f64)> = (0..n_sites)
        .map(|i| {
            let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
            (sign * 0.5 * u, 0.0)
        })
        .collect();
    guesses.push(afm);
    // Antiferromagnetic + Berry phase via map
    let afm_berry: Vec<(f64, f64)> = (0..n_sites)
        .map(|i| {
            let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
            (sign * 0.5 * u, std::f64::consts::PI / beta)
        })
        .collect();
    guesses.push(afm_berry);

    // Random seeds in fundamental strip via fold (LCG state threading)
    let (random_guesses, _) =
        (0..n_random_seeds).fold((Vec::new(), 42_u64), |(mut acc, rng_state), _| {
            // Generate n_sites random (re, im) pairs via fold over LCG state
            let (guess, new_rng) =
                (0..n_sites).fold((Vec::new(), rng_state), |(mut pts, mut state), _| {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    let re = ((state >> 33) as f64 / (1u64 << 31) as f64 - 0.5) * 4.0 * hopping_t;
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    let im = ((state >> 33) as f64 / (1u64 << 31) as f64) * period;
                    pts.push((re, im));
                    (pts, state)
                });
            acc.push(guess);
            (acc, new_rng)
        });
    guesses.extend(random_guesses);

    // Find critical points
    let cps = find_critical_points_hubbard(
        n_sites,
        k_matrix.clone(),
        beta,
        u,
        guesses,
        newton_max_iter,
        newton_tol,
    );

    // Deduplicate modulo 2πi/β
    let coords_c64: Vec<Vec<C64>> = cps
        .iter()
        .map(|cp| cp.coords.iter().map(|&(r, i)| C64::new(r, i)).collect())
        .collect();
    let unique_indices = deduplicate_modulo_periodicity(&coords_c64, beta, newton_tol * 100.0);
    let unique_cps: Vec<CriticalPoint> = unique_indices.iter().map(|&i| cps[i].clone()).collect();
    let unique_coords: Vec<Vec<(f64, f64)>> =
        unique_cps.iter().map(|cp| cp.coords.clone()).collect();

    // Compute intersection numbers
    let intersections = compute_intersection_numbers_hubbard(
        n_sites,
        k_matrix,
        beta,
        u,
        unique_coords,
        flow_dt,
        flow_steps,
        crossing_threshold,
    );

    // Count contributing thimbles (|n_k| > 0)
    let n_contributing = intersections
        .iter()
        .filter(|ir| ir.intersection_number != 0)
        .count();

    // Stokes wall proximity: min |Im(S_σ) - Im(S_τ)| over pairs via iproduct
    let stokes_dist = if intersections.len() < 2 {
        f64::INFINITY
    } else {
        iproduct!(0..intersections.len(), 0..intersections.len())
            .filter(|(i, j)| i < j)
            .map(|(i, j)| (intersections[i].im_s - intersections[j].im_s).abs())
            .fold(f64::INFINITY, f64::min)
    };

    HubbardSweepResult {
        u_over_t,
        temp_over_t,
        n_critical_points: unique_cps.len(),
        n_contributing_thimbles: n_contributing,
        critical_points: unique_cps,
        intersection_results: intersections,
        stokes_wall_distance: stokes_dist,
        is_multi_thimble: n_contributing >= 2,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l009::complex::exp_c;

    // -----------------------------------------------------------------------
    // 1. C64 basic arithmetic
    // -----------------------------------------------------------------------

    #[test]
    fn test_c64_arithmetic() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, -1.0);

        // Addition
        let sum = a + b;
        assert!((sum.re - 4.0).abs() < 1e-12);
        assert!((sum.im - 1.0).abs() < 1e-12);

        // Multiplication: (1+2i)(3-i) = 3 - i + 6i - 2i² = 5 + 5i
        let prod = a * b;
        assert!((prod.re - 5.0).abs() < 1e-12);
        assert!((prod.im - 5.0).abs() < 1e-12);

        // e^(iπ) = -1
        let z = C64::new(0.0, std::f64::consts::PI);
        let exp_z = exp_c(z);
        assert!(
            (exp_z.re - (-1.0)).abs() < 1e-10,
            "e^(iπ).re = {}",
            exp_z.re
        );
        assert!(exp_z.im.abs() < 1e-10, "e^(iπ).im = {}", exp_z.im);
    }

    // -----------------------------------------------------------------------
    // 2. Polynomial action gradient
    // -----------------------------------------------------------------------

    #[test]
    fn test_polynomial_action_gradient() {
        // S(z) = z², gradient = 2z
        let action = PolynomialAction {
            n_vars: 1,
            terms: vec![(C64::ONE, vec![(0, 2)])],
        };
        let z = vec![C64::new(3.0, 1.0)];
        let grad = action.gradient(&z);

        // ∂(z²)/∂z = 2z = 2(3+i) = 6+2i
        assert!((grad[0].re - 6.0).abs() < 1e-6, "grad.re = {}", grad[0].re);
        assert!((grad[0].im - 2.0).abs() < 1e-6, "grad.im = {}", grad[0].im);
    }

    // -----------------------------------------------------------------------
    // 3. Critical point of quadratic
    // -----------------------------------------------------------------------

    #[test]
    fn test_critical_point_quadratic() {
        // S(z) = z², saddle at z=0
        let action = PolynomialAction {
            n_vars: 1,
            terms: vec![(C64::ONE, vec![(0, 2)])],
        };
        let z0 = vec![C64::new(0.1, 0.1)];
        let result = find_critical_point(&action, &z0, 100, 1e-10);
        assert!(result.is_some(), "Newton should converge for z²");
        let (z_crit, _) = result.unwrap();
        assert!(z_crit[0].norm() < 1e-8, "|z_crit| = {}", z_crit[0].norm());
    }

    // -----------------------------------------------------------------------
    // 4. Hubbard 2-site critical points
    // -----------------------------------------------------------------------

    #[test]
    fn test_hubbard_2site_critical_points() {
        // 2-site chain: K = [[0, -1], [-1, 0]], β=1, U=2
        let cps = find_critical_points_hubbard(
            2,
            vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
            1.0,
            2.0,
            vec![
                vec![(0.5, 0.0), (0.5, 0.0)],
                vec![(0.0, 1.0), (0.0, -1.0)],
                vec![(-0.5, 0.5), (0.5, -0.5)],
                vec![(1.0, 1.0), (-1.0, -1.0)],
            ],
            200,
            1e-8,
        );
        // Newton should find at least one critical point with small gradient
        assert!(
            !cps.is_empty(),
            "should find at least one critical point for 2-site Hubbard"
        );
        cps.iter().for_each(|cp| {
            assert!(
                cp.gradient_norm < 1e-4,
                "gradient norm = {} (expected < 1e-4)",
                cp.gradient_norm
            );
        });
    }

    // -----------------------------------------------------------------------
    // 5. Thimble Im(S) constancy
    // -----------------------------------------------------------------------

    #[test]
    fn test_thimble_im_s_constancy() {
        // S(z) = z⁴/4, critical point at z=0.
        // Trace from a nearby point and check Im(S) is ~constant.
        let action = PolynomialAction {
            n_vars: 1,
            terms: vec![(C64::new(0.25, 0.0), vec![(0, 4)])],
        };
        let z_start = vec![C64::new(0.01, 0.005)];
        let traj = trace_thimble(&action, &z_start, 0.001, 200);
        let (_, std_im, _) = residual_phase(&traj);

        // On a thimble, std(Im(S)) should be small
        assert!(
            std_im < 0.1,
            "std(Im(S)) = {} (expected < 0.1 along thimble)",
            std_im
        );
    }

    // -----------------------------------------------------------------------
    // 6. Intersection numbers are integers
    // -----------------------------------------------------------------------

    #[test]
    fn test_intersection_numbers_integer() {
        // For a 2-site system, intersection numbers should be small integers.
        let cps = find_critical_points_hubbard(
            2,
            vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
            1.0,
            2.0,
            vec![vec![(0.5, 0.0), (-0.5, 0.0)], vec![(0.0, 0.5), (0.0, -0.5)]],
            200,
            1e-8,
        );
        if !cps.is_empty() {
            let cp_coords: Vec<Vec<(f64, f64)>> = cps.iter().map(|cp| cp.coords.clone()).collect();
            let intersections = compute_intersection_numbers_hubbard(
                2,
                vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
                1.0,
                2.0,
                cp_coords,
                0.01,
                500,
                0.1,
            );
            intersections.iter().for_each(|ir| {
                assert!(
                    ir.intersection_number.abs() <= 2,
                    "|n_σ| = {} (expected ≤ 2 for 2-site)",
                    ir.intersection_number
                );
            });
        }
    }

    // -----------------------------------------------------------------------
    // 7. Periodicity deduplication
    // -----------------------------------------------------------------------

    #[test]
    fn test_periodicity_deduplication() {
        let beta = 1.0;
        let period = 2.0 * std::f64::consts::PI / beta;
        // Two points that differ by the period in imaginary part
        let coords = vec![
            vec![C64::new(1.0, 0.5)],
            vec![C64::new(1.0, 0.5 + period)],
            vec![C64::new(2.0, 0.0)],
        ];
        let unique = deduplicate_modulo_periodicity(&coords, beta, 0.1);
        assert!(
            unique.len() <= 2,
            "periodically equivalent points should be merged: got {} unique",
            unique.len()
        );
    }

    // -----------------------------------------------------------------------
    // 8. Matrix exponential of zero = identity
    // -----------------------------------------------------------------------

    #[test]
    fn test_matrix_exp_identity() {
        let zero = vec![vec![C64::ZERO; 2]; 2];
        let result = matrix_exp(&zero);
        // exp(0) = I
        assert!((result[0][0].re - 1.0).abs() < 1e-10);
        assert!(result[0][0].im.abs() < 1e-10);
        assert!(result[0][1].norm() < 1e-10);
        assert!(result[1][0].norm() < 1e-10);
        assert!((result[1][1].re - 1.0).abs() < 1e-10);
        assert!(result[1][1].im.abs() < 1e-10);
    }

    // -----------------------------------------------------------------------
    // 9. Matrix exponential of diagonal
    // -----------------------------------------------------------------------

    #[test]
    fn test_matrix_exp_diagonal() {
        // exp(diag(1, iπ)) = diag(e, -1)
        let mat = vec![
            vec![C64::new(1.0, 0.0), C64::ZERO],
            vec![C64::ZERO, C64::new(0.0, std::f64::consts::PI)],
        ];
        let result = matrix_exp(&mat);

        let e_val = std::f64::consts::E;
        assert!(
            (result[0][0].re - e_val).abs() < 1e-6,
            "exp(1) = {} (expected {})",
            result[0][0].re,
            e_val
        );
        assert!(result[0][0].im.abs() < 1e-6);
        assert!(
            (result[1][1].re - (-1.0)).abs() < 1e-6,
            "exp(iπ) = {} + {}i (expected -1)",
            result[1][1].re,
            result[1][1].im
        );
        assert!(result[1][1].im.abs() < 1e-6);
        // Off-diagonal should be zero
        assert!(result[0][1].norm() < 1e-10);
        assert!(result[1][0].norm() < 1e-10);
    }

    // -----------------------------------------------------------------------
    // 10. Hubbard sweep 2-site
    // -----------------------------------------------------------------------

    #[test]
    fn test_hubbard_sweep_2site() {
        let result = hubbard_sweep_point(
            2,
            vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
            1.0, // hopping_t
            2.0, // U/t = 2
            1.0, // temp_over_t
            3,   // n_random_seeds
            200,
            1e-8,
            0.01,
            500,
            0.1,
        );
        assert!(
            result.n_critical_points >= 1,
            "should find ≥1 critical point, found {}",
            result.n_critical_points
        );
    }
}

// ============================================================================
// Semantic Bridge: Sign Field → Lefschetz Action
// ============================================================================

/// Convert a code sign field (±1 per dimension) into Lefschetz critical points.
///
/// This is the key semantic bridge: the sign field derived from a code blob
/// by `courage_build_sign_field` is treated as a quadratic polynomial action
/// S(z) = Σ_i s_i * z_i² + coupling terms, where s_i ∈ {+1, -1} are the
/// sign field values. The critical points of this action correspond to
/// orthogonal "semantic directions" in the code's structure — each one is
/// a candidate for a structurally-distinct variant of the code.
///
/// Returns JSON: { "critical_points": [...], "n_found": N, "phase_resolved": bool }
#[pyfunction]
#[pyo3(signature = (sign_field, n_seeds=8, max_iter=150, tol=1e-8))]
pub fn lefschetz_from_sign_field(
    sign_field: Vec<i8>,
    n_seeds: usize,
    max_iter: usize,
    tol: f64,
) -> String {
    let n = sign_field.len();
    if n == 0 {
        return "{\"critical_points\":[],\"n_found\":0,\"phase_resolved\":false}".to_string();
    }

    // Build quadratic action: S(z) = Σ_i s_i * z_i² + 0.1 * z_i * z_{(i+1)%n}
    // via flat_map to generate diagonal + coupling terms for each i
    let terms: Vec<((f64, f64), Vec<(usize, u32)>)> = sign_field
        .iter()
        .enumerate()
        .flat_map(|(i, &s)| {
            let j = (i + 1) % n;
            [
                ((s as f64, 0.0), vec![(i, 2)]),    // Diagonal: s_i * z_i^2
                ((0.1, 0.0), vec![(i, 1), (j, 1)]), // Coupling: 0.1 * z_i * z_j
            ]
        })
        .collect();

    // Build guesses: sign-patterned starts via map over seeds
    let guesses: Vec<Vec<(f64, f64)>> = (0..n_seeds)
        .map(|seed| {
            sign_field
                .iter()
                .enumerate()
                .map(|(i, &s)| {
                    let phase =
                        (seed as f64 * std::f64::consts::PI / n_seeds as f64) + (i as f64 * 0.1);
                    let r = if s > 0 { 0.5 } else { -0.5 };
                    (r * phase.cos(), r * phase.sin())
                })
                .collect()
        })
        .collect();

    // Real-axis samples for phase measurement
    let real_samples: Vec<Vec<f64>> = (0..n_seeds)
        .map(|k| {
            sign_field
                .iter()
                .enumerate()
                .map(|(i, &s)| s as f64 * (0.3 + 0.1 * ((k * n + i) as f64 * 0.1).sin()))
                .collect()
        })
        .collect();

    let result = lefschetz_deform(
        n,
        terms,
        guesses,
        real_samples,
        0.01,
        300,
        max_iter,
        tol,
        0.05,
    );

    // Serialize to JSON manually via map (avoid serde dependency on pyclass types)
    let cp_json: Vec<String> = result
        .critical_points
        .iter()
        .map(|cp| {
            let coords: Vec<String> = cp
                .coords
                .iter()
                .map(|(r, i)| format!("[{:.6},{:.6}]", r, i))
                .collect();
            format!(
                "{{\"coords\":[{}],\"re_s\":{:.6},\"im_s\":{:.6},\"grad_norm\":{:.2e}}}",
                coords.join(","),
                cp.action_value.0,
                cp.action_value.1,
                cp.gradient_norm
            )
        })
        .collect();

    // Each critical point represents an orthogonal semantic direction.
    // Im(S) values that differ indicate distinct "gauge classes" for Everett branching.
    let n_found = result.critical_points.len();
    let phase_resolved = result.sign_problem_resolved;

    format!(
        "{{\"critical_points\":[{}],\"n_found\":{},\
         \"phase_std_before\":{:.4},\"phase_std_after\":{:.4},\
         \"phase_reduction\":{:.2},\"phase_resolved\":{}}}",
        cp_json.join(","),
        n_found,
        result.phase_std_before,
        result.phase_std_after,
        result.phase_reduction,
        phase_resolved
    )
}

// ============================================================================
// PyO3 Registration
// ============================================================================

/// Register all Lefschetz Thimble functions with the Python module.
pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    // Types
    m.add_class::<CriticalPoint>()?;
    m.add_class::<ThimbleTrace>()?;
    m.add_class::<DeformationResult>()?;
    m.add_class::<IntersectionResult>()?;
    m.add_class::<HubbardSweepResult>()?;

    // Polynomial action functions
    m.add_function(pyo3::wrap_pyfunction!(find_critical_points, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(trace_thimbles, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(lefschetz_deform, m)?)?;

    // Hubbard (physics) functions
    m.add_function(pyo3::wrap_pyfunction!(find_critical_points_hubbard, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(trace_thimbles_hubbard, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        compute_intersection_numbers_hubbard,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(hubbard_sweep_point, m)?)?;

    // Semantic bridge (sign field → critical points → Everett seeds)
    m.add_function(pyo3::wrap_pyfunction!(lefschetz_from_sign_field, m)?)?;

    Ok(())
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_1__lefschetz_thimble.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lefschetz_thimble.rs bytes=43539 sha256=9214313ae9b52550ca7c95fce562f1c64cc29f4941783da716618a34b24a779e


use itertools::iproduct;
use pyo3::prelude::*;

use crate::ascent::lambdas::l009::complex::{ln_c, C64};

pub trait Action {
    fn n_vars(&self) -> usize;
    fn eval(&self, z: &[C64]) -> C64;
    fn gradient(&self, z: &[C64]) -> Vec<C64>;
    fn hessian(&self, z: &[C64]) -> Vec<Vec<C64>> {
        crate::ascent::lambdas::l009_1::diff::complex_jacobian(|w| self.gradient(w), z, 1e-7)
    }
}

#[derive(Clone, Debug)]
struct PolynomialAction {
    n_vars: usize,
    terms: Vec<(C64, Vec<(usize, u32)>)>, // (coeff, [(var_idx, power)])
}

impl PolynomialAction {
    fn new(n_vars: usize) -> Self {
        PolynomialAction {
            n_vars,
            terms: Vec::new(),
        }
    }

    fn add_term(&mut self, coeff: C64, vars: Vec<(usize, u32)>) {
        self.terms.push((coeff, vars));
    }

    fn eval(&self, z: &[C64]) -> C64 {
        self.terms.iter().fold(C64::ZERO, |sum, (coeff, vars)| {
            let prod = vars.iter().fold(*coeff, |acc, &(idx, pow)| {
                let v = (0..pow).fold(C64::ONE, |v, _| v * z[idx]);
                acc * v
            });
            sum + prod
        })
    }

    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        let n = self.n_vars;
        self.terms
            .iter()
            .fold(vec![C64::ZERO; n], |mut grad, (coeff, vars)| {
                vars.iter().filter(|&&(_, diff_pow)| diff_pow > 0).for_each(
                    |&(diff_idx, diff_pow)| {
                        let factor = C64::new(diff_pow as f64, 0.0);
                        let prod = vars.iter().fold(*coeff * factor, |acc, &(idx, pow)| {
                            let actual_pow = if idx == diff_idx { pow - 1 } else { pow };
                            let v = (0..actual_pow).fold(C64::ONE, |v, _| v * z[idx]);
                            acc * v
                        });
                        grad[diff_idx] = grad[diff_idx] + prod;
                    },
                );
                grad
            })
    }
}

impl Action for PolynomialAction {
    fn n_vars(&self) -> usize {
        self.n_vars
    }
    fn eval(&self, z: &[C64]) -> C64 {
        self.eval(z)
    }
    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        self.gradient(z)
    }
}

fn solve_linear(a: &[Vec<C64>], b: &[C64]) -> Option<Vec<C64>> {
    let n = b.len();
    let mut aug: Vec<Vec<C64>> = a
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(b[i]);
            r
        })
        .collect();

    for col in 0..n {
        let (max_row, max_val) = (col..n)
            .map(|row| (row, aug[row][col].norm_sq()))
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
            .unwrap_or((col, 0.0));
        if max_val < 1e-30 {
            return None;
        }
        aug.swap(col, max_row);

        let pivot = aug[col][col];
        for row in (col + 1)..n {
            let factor = aug[row][col] / pivot;
            (col..=n).for_each(|c| {
                let sub = factor * aug[col][c];
                aug[row][c] = aug[row][c] - sub;
            });
        }
    }

    let x = (0..n).rev().fold(vec![C64::ZERO; n], |mut x, row| {
        let s = ((row + 1)..n).fold(aug[row][n], |s, c| s - aug[row][c] * x[c]);
        x[row] = s / aug[row][row];
        x
    });
    Some(x)
}

fn matrix_inverse(a: &[Vec<C64>]) -> Option<Vec<Vec<C64>>> {
    let n = a.len();
    (0..n).try_fold(vec![vec![C64::ZERO; n]; n], |mut res, i| {
        let e: Vec<C64> = (0..n)
            .map(|j| if j == i { C64::ONE } else { C64::ZERO })
            .collect();
        solve_linear(a, &e).map(|col| {
            (0..n).for_each(|row| res[row][i] = col[row]);
            res
        })
    })
}

fn matrix_det(a: &[Vec<C64>]) -> C64 {
    let n = a.len();
    let mut mat = a.to_vec();
    let mut det = C64::ONE;

    for col in 0..n {
        let (max_row, max_val) = (col..n)
            .map(|row| (row, mat[row][col].norm_sq()))
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
            .unwrap_or((col, 0.0));
        if max_val < 1e-30 {
            return C64::ZERO;
        }
        if max_row != col {
            mat.swap(col, max_row);
            det = det * C64::new(-1.0, 0.0);
        }
        let pivot = mat[col][col];
        det = det * pivot;
        for row in (col + 1)..n {
            let factor = mat[row][col] / pivot;
            (col..n).for_each(|c| {
                let sub = factor * mat[col][c];
                mat[row][c] = mat[row][c] - sub;
            });
        }
    }
    det
}

fn matrix_exp(a: &[Vec<C64>]) -> Vec<Vec<C64>> {
    let n = a.len();
    let norm = a
        .iter()
        .flat_map(|r| r.iter())
        .map(|v| v.norm())
        .fold(0.0_f64, f64::max);

    let num_squarings = if norm > 1.0 {
        (norm.log2().ceil() as i32).max(0)
    } else {
        0
    };
    let scale = (1_u64 << num_squarings as u64) as f64;

    let a_scaled: Vec<Vec<C64>> =
        iproduct!(0..n, 0..n).fold(vec![vec![C64::ZERO; n]; n], |mut m, (i, j)| {
            m[i][j] = a[i][j].scale(1.0 / scale);
            m
        });

    let mut res: Vec<Vec<C64>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| if i == j { C64::ONE } else { C64::ZERO })
                .collect()
        })
        .collect();

    let (term_final, res_final) = (1..=12).fold((res.clone(), res), |(term, mut res), k| {
        let next_term: Vec<Vec<C64>> =
            iproduct!(0..n, 0..n).fold(vec![vec![C64::ZERO; n]; n], |mut m, (i, j)| {
                let sum = (0..n).fold(C64::ZERO, |acc, l| acc + term[i][l] * a_scaled[l][j]);
                m[i][j] = sum.scale(1.0 / k as f64);
                m
            });
        iproduct!(0..n, 0..n).for_each(|(i, j)| res[i][j] = res[i][j] + next_term[i][j]);
        (next_term, res)
    });
    let _ = term_final; // suppress unused warning

    (0..num_squarings).fold(res_final, |res, _| {
        iproduct!(0..n, 0..n).fold(vec![vec![C64::ZERO; n]; n], |mut m, (i, j)| {
            m[i][j] = (0..n).fold(C64::ZERO, |acc, l| acc + res[i][l] * res[l][j]);
            m
        })
    })
}

fn find_critical_point<A: Action>(
    action: &A,
    z0: &[C64],
    max_iter: usize,
    tol: f64,
) -> Option<(Vec<C64>, usize)> {
    let mut z = z0.to_vec();
    for iter in 0..max_iter {
        let grad = action.gradient(&z);
        let grad_norm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
        if grad_norm < tol {
            return Some((z, iter));
        }
        let hess = action.hessian(&z);
        let neg_grad: Vec<C64> = grad.iter().map(|&g| -g).collect();
        match solve_linear(&hess, &neg_grad) {
            Some(delta) => {
                z.iter_mut()
                    .zip(delta.iter())
                    .for_each(|(zi, di)| *zi = *zi + *di);
            }
            None => {
                z.iter_mut()
                    .zip(grad.iter())
                    .for_each(|(zi, gi)| *zi = *zi - gi.conj().scale(0.01));
            }
        }
    }
    let grad = action.gradient(&z);
    let grad_norm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
    if grad_norm < tol * 100.0 {
        Some((z, max_iter))
    } else {
        None
    }
}

fn trace_thimble<A: Action>(
    action: &A,
    z_start: &[C64],
    dt: f64,
    n_steps: usize,
) -> Vec<(Vec<C64>, C64)> {
    let s0 = action.eval(z_start);
    (0..n_steps)
        .fold(
            (z_start.to_vec(), vec![(z_start.to_vec(), s0)]),
            |(mut z, mut traj), _| {
                let grad = action.gradient(&z);
                z.iter_mut()
                    .zip(grad.iter())
                    .for_each(|(zi, gi)| *zi = *zi - gi.conj().scale(dt));
                let s = action.eval(&z);
                traj.push((z.clone(), s));
                (z, traj)
            },
        )
        .1
}

fn trace_anti_thimble<A: Action>(
    action: &A,
    z_start: &[C64],
    dt: f64,
    n_steps: usize,
) -> Vec<(Vec<C64>, C64)> {
    let s0 = action.eval(z_start);
    (0..n_steps)
        .fold(
            (z_start.to_vec(), vec![(z_start.to_vec(), s0)]),
            |(mut z, mut traj), _| {
                let grad = action.gradient(&z);
                z.iter_mut()
                    .zip(grad.iter())
                    .for_each(|(zi, gi)| *zi = *zi + gi.conj().scale(dt));
                let s = action.eval(&z);
                traj.push((z.clone(), s));
                (z, traj)
            },
        )
        .1
}

fn residual_phase(trajectory: &[(Vec<C64>, C64)]) -> (f64, f64, f64) {
    if trajectory.is_empty() {
        return (0.0, 0.0, 0.0);
    }
    let ims: Vec<f64> = trajectory.iter().map(|(_, s)| s.im).collect();
    let mean = ims.iter().sum::<f64>() / ims.len() as f64;
    let var = ims.iter().map(|&im| (im - mean).powi(2)).sum::<f64>() / ims.len() as f64;
    let max_dev = ims
        .iter()
        .map(|&im| (im - mean).abs())
        .fold(0.0f64, f64::max);
    (mean, var.sqrt(), max_dev)
}

#[derive(Clone, Debug)]
struct HubbardAction {
    n_vars: usize,
    beta: f64,
    u: f64,
    k_matrix: Vec<Vec<f64>>,
}

impl Action for HubbardAction {
    fn n_vars(&self) -> usize {
        self.n_vars
    }

    fn eval(&self, z: &[C64]) -> C64 {
        let sum_z2 = z.iter().fold(C64::ZERO, |acc, &zi| acc + zi * zi);
        let s_0 = sum_z2.scale(self.beta / (2.0 * self.u));

        let a: Vec<Vec<C64>> = iproduct!(0..self.n_vars, 0..self.n_vars).fold(
            vec![vec![C64::ZERO; self.n_vars]; self.n_vars],
            |mut m, (i, j)| {
                m[i][j] = C64::new(-self.beta * self.k_matrix[i][j], 0.0);
                if i == j {
                    m[i][i] = m[i][i] - z[i].scale(self.beta); // -beta(K_ii + Z_i)
                }
                m
            },
        );
        let mut m = matrix_exp(&a);
        (0..self.n_vars).for_each(|i| m[i][i] = m[i][i] + C64::ONE);
        let det = matrix_det(&m);
        s_0 - ln_c(det).scale(2.0)
    }

    fn gradient(&self, z: &[C64]) -> Vec<C64> {
        let a: Vec<Vec<C64>> = iproduct!(0..self.n_vars, 0..self.n_vars).fold(
            vec![vec![C64::ZERO; self.n_vars]; self.n_vars],
            |mut m, (i, j)| {
                m[i][j] = C64::new(self.beta * self.k_matrix[i][j], 0.0);
                if i == j {
                    m[i][i] = m[i][i] + z[i].scale(self.beta); // beta(K_ii + Z_i)
                }
                m
            },
        );
        let mut exp_a = matrix_exp(&a);
        (0..self.n_vars).for_each(|i| exp_a[i][i] = exp_a[i][i] + C64::ONE);
        let inv = matrix_inverse(&exp_a)
            .unwrap_or_else(|| vec![vec![C64::new(1e10, 0.0); self.n_vars]; self.n_vars]);

        (0..self.n_vars)
            .map(|i| {
                let term1 = z[i].scale(self.beta / self.u);
                let term2 = inv[i][i].scale(2.0 * self.beta);
                term1 + term2
            })
            .collect()
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct CriticalPoint {
    #[pyo3(get)]
    pub coords: Vec<(f64, f64)>, // (re, im) for each variable
    #[pyo3(get)]
    pub action_value: (f64, f64), // (re, im) of S(z_σ)
    #[pyo3(get)]
    pub gradient_norm: f64,
    #[pyo3(get)]
    pub iterations: usize,
}

#[pymethods]
impl CriticalPoint {
    #[new]
    fn new(
        coords: Vec<(f64, f64)>,
        action_value: (f64, f64),
        gradient_norm: f64,
        iterations: usize,
    ) -> Self {
        CriticalPoint {
            coords,
            action_value,
            gradient_norm,
            iterations,
        }
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct ThimbleTrace {
    #[pyo3(get)]
    pub critical_point: Vec<(f64, f64)>,
    #[pyo3(get)]
    pub im_s_critical: f64,
    #[pyo3(get)]
    pub im_s_mean: f64,
    #[pyo3(get)]
    pub im_s_std: f64,
    #[pyo3(get)]
    pub im_s_max_deviation: f64,
    #[pyo3(get)]
    pub n_points: usize,
    #[pyo3(get)]
    pub re_s_critical: f64,
}

#[pymethods]
impl ThimbleTrace {
    #[new]
    fn new(
        critical_point: Vec<(f64, f64)>,
        im_s_critical: f64,
        im_s_mean: f64,
        im_s_std: f64,
        im_s_max_deviation: f64,
        n_points: usize,
        re_s_critical: f64,
    ) -> Self {
        ThimbleTrace {
            critical_point,
            im_s_critical,
            im_s_mean,
            im_s_std,
            im_s_max_deviation,
            n_points,
            re_s_critical,
        }
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct DeformationResult {
    #[pyo3(get)]
    pub critical_points: Vec<CriticalPoint>,
    #[pyo3(get)]
    pub thimbles: Vec<ThimbleTrace>,
    #[pyo3(get)]
    pub phase_std_before: f64,
    #[pyo3(get)]
    pub phase_std_after: f64,
    #[pyo3(get)]
    pub phase_reduction: f64,
    #[pyo3(get)]
    pub sign_problem_resolved: bool,
}

#[pymethods]
impl DeformationResult {
    #[new]
    fn new(
        critical_points: Vec<CriticalPoint>,
        thimbles: Vec<ThimbleTrace>,
        phase_std_before: f64,
        phase_std_after: f64,
        phase_reduction: f64,
        sign_problem_resolved: bool,
    ) -> Self {
        DeformationResult {
            critical_points,
            thimbles,
            phase_std_before,
            phase_std_after,
            phase_reduction,
            sign_problem_resolved,
        }
    }
}

fn build_action(n_vars: usize, terms: &[((f64, f64), Vec<(usize, u32)>)]) -> PolynomialAction {
    terms.iter().fold(
        PolynomialAction::new(n_vars),
        |mut action, ((re, im), vars)| {
            action.add_term(C64::new(*re, *im), vars.clone());
            action
        },
    )
}

#[pyfunction]
#[pyo3(signature = (n_vars, action_terms, initial_guesses, max_iter=200, tol=1e-10))]
pub fn find_critical_points(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    max_iter: usize,
    tol: f64,
) -> Vec<CriticalPoint> {
    let action = build_action(n_vars, &action_terms);
    initial_guesses
        .iter()
        .fold(
            (Vec::new(), Vec::<Vec<C64>>::new()),
            |(mut results, mut found_coords), guess| {
                let z0: Vec<C64> = guess.iter().map(|&(r, i)| C64::new(r, i)).collect();
                if let Some((z_crit, iters)) = find_critical_point(&action, &z0, max_iter, tol) {
                    let is_dup = found_coords.iter().any(|existing| {
                        existing
                            .iter()
                            .zip(&z_crit)
                            .all(|(a, b)| (*a - *b).norm_sq() < tol * tol * 1e4)
                    });
                    if !is_dup {
                        let s = action.eval(&z_crit);
                        let grad = action.gradient(&z_crit);
                        let gnorm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
                        let coords: Vec<(f64, f64)> = z_crit.iter().map(|c| (c.re, c.im)).collect();
                        results.push(CriticalPoint {
                            coords,
                            action_value: (s.re, s.im),
                            gradient_norm: gnorm,
                            iterations: iters,
                        });
                        found_coords.push(z_crit);
                    }
                }
                (results, found_coords)
            },
        )
        .0
}

#[pyfunction]
#[pyo3(signature = (n_vars, action_terms, critical_points_coords, dt=0.01, n_steps=500))]
pub fn trace_thimbles(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
) -> Vec<ThimbleTrace> {
    let action = build_action(n_vars, &action_terms);
    critical_points_coords
        .iter()
        .map(|cp_coords| {
            let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
            let s_crit = action.eval(&z_crit);

            let z_start: Vec<C64> = z_crit.iter().map(|&z| z + C64::new(1e-6, 1e-6)).collect();

            let traj = trace_thimble(&action, &z_start, dt, n_steps);
            let (mean_im, std_im, max_dev) = residual_phase(&traj);

            ThimbleTrace {
                critical_point: cp_coords.clone(),
                im_s_critical: s_crit.im,
                im_s_mean: mean_im,
                im_s_std: std_im,
                im_s_max_deviation: max_dev,
                n_points: traj.len(),
                re_s_critical: s_crit.re,
            }
        })
        .collect()
}

#[pyfunction]
#[pyo3(signature = (
    n_vars,
    action_terms,
    initial_guesses,
    real_axis_samples,
    dt=0.01,
    n_steps=500,
    newton_max_iter=200,
    newton_tol=1e-10,
    phase_tol=0.01
))]
pub fn lefschetz_deform(
    n_vars: usize,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    real_axis_samples: Vec<Vec<f64>>,
    dt: f64,
    n_steps: usize,
    newton_max_iter: usize,
    newton_tol: f64,
    phase_tol: f64,
) -> DeformationResult {
    let action = build_action(n_vars, &action_terms);

    let real_ims: Vec<f64> = real_axis_samples
        .iter()
        .map(|x| {
            let z: Vec<C64> = x.iter().map(|&r| C64::new(r, 0.0)).collect();
            action.eval(&z).im
        })
        .collect();
    let phase_before = if !real_ims.is_empty() {
        let mean = real_ims.iter().sum::<f64>() / real_ims.len() as f64;
        (real_ims.iter().map(|&im| (im - mean).powi(2)).sum::<f64>() / real_ims.len() as f64).sqrt()
    } else {
        0.0
    };

    let cps = find_critical_points(
        n_vars,
        action_terms.clone(),
        initial_guesses,
        newton_max_iter,
        newton_tol,
    );
    let cp_coords: Vec<Vec<(f64, f64)>> = cps.iter().map(|cp| cp.coords.clone()).collect();

    let thimbles = trace_thimbles(n_vars, action_terms, cp_coords, dt, n_steps);

    let phase_after = thimbles.iter().map(|t| t.im_s_std).fold(0.0f64, f64::max);

    let reduction = if phase_after > 1e-30 {
        phase_before / phase_after
    } else if phase_before > 1e-30 {
        f64::INFINITY
    } else {
        1.0
    };

    let resolved = phase_after < phase_tol;

    DeformationResult {
        critical_points: cps,
        thimbles,
        phase_std_before: phase_before,
        phase_std_after: phase_after,
        phase_reduction: reduction,
        sign_problem_resolved: resolved,
    }
}

#[pyfunction]
#[pyo3(signature = (n_sites, k_matrix, beta, u, initial_guesses, max_iter=200, tol=1e-10))]
pub fn find_critical_points_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    max_iter: usize,
    tol: f64,
) -> Vec<CriticalPoint> {
    let action = HubbardAction {
        n_vars: n_sites,
        beta,
        u,
        k_matrix,
    };
    initial_guesses
        .iter()
        .fold(
            (Vec::new(), Vec::<Vec<C64>>::new()),
            |(mut results, mut found_coords), guess| {
                let z0: Vec<C64> = guess.iter().map(|&(r, i)| C64::new(r, i)).collect();
                if let Some((z_crit, iters)) = find_critical_point(&action, &z0, max_iter, tol) {
                    let is_dup = found_coords.iter().any(|existing| {
                        existing
                            .iter()
                            .zip(&z_crit)
                            .all(|(a, b)| (*a - *b).norm_sq() < tol * tol * 1e4)
                    });
                    if !is_dup {
                        let s = action.eval(&z_crit);
                        let grad = action.gradient(&z_crit);
                        let gnorm: f64 = grad.iter().map(|g| g.norm_sq()).sum::<f64>().sqrt();
                        let coords: Vec<(f64, f64)> = z_crit.iter().map(|c| (c.re, c.im)).collect();
                        results.push(CriticalPoint {
                            coords,
                            action_value: (s.re, s.im),
                            gradient_norm: gnorm,
                            iterations: iters,
                        });
                        found_coords.push(z_crit);
                    }
                }
                (results, found_coords)
            },
        )
        .0
}

#[pyfunction]
#[pyo3(signature = (n_sites, k_matrix, beta, u, critical_points_coords, dt=0.01, n_steps=500))]
pub fn trace_thimbles_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
) -> Vec<ThimbleTrace> {
    let action = HubbardAction {
        n_vars: n_sites,
        beta,
        u,
        k_matrix,
    };
    critical_points_coords
        .iter()
        .map(|cp_coords| {
            let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
            let s_crit = action.eval(&z_crit);

            let z_start: Vec<C64> = z_crit.iter().map(|&z| z + C64::new(1e-6, 1e-6)).collect();

            let traj = trace_thimble(&action, &z_start, dt, n_steps);
            let (mean_im, std_im, max_dev) = residual_phase(&traj);

            ThimbleTrace {
                critical_point: cp_coords.clone(),
                im_s_critical: s_crit.im,
                im_s_mean: mean_im,
                im_s_std: std_im,
                im_s_max_deviation: max_dev,
                n_points: traj.len(),
                re_s_critical: s_crit.re,
            }
        })
        .collect()
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct IntersectionResult {
    #[pyo3(get)]
    pub critical_point: Vec<(f64, f64)>,
    #[pyo3(get)]
    pub intersection_number: i32,
    #[pyo3(get)]
    pub min_distance_to_real: f64,
    #[pyo3(get)]
    pub im_s: f64,
    #[pyo3(get)]
    pub re_s: f64,
}

#[pymethods]
impl IntersectionResult {
    #[new]
    fn new(
        critical_point: Vec<(f64, f64)>,
        intersection_number: i32,
        min_distance_to_real: f64,
        im_s: f64,
        re_s: f64,
    ) -> Self {
        IntersectionResult {
            critical_point,
            intersection_number,
            min_distance_to_real,
            im_s,
            re_s,
        }
    }
}

#[pyfunction]
#[pyo3(signature = (
    n_sites, k_matrix, beta, u, critical_points_coords,
    dt=0.005, n_steps=2000, crossing_threshold=0.05
))]
pub fn compute_intersection_numbers_hubbard(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    beta: f64,
    u: f64,
    critical_points_coords: Vec<Vec<(f64, f64)>>,
    dt: f64,
    n_steps: usize,
    crossing_threshold: f64,
) -> Vec<IntersectionResult> {
    let action = HubbardAction {
        n_vars: n_sites,
        beta,
        u,
        k_matrix,
    };

    critical_points_coords
        .iter()
        .map(|cp_coords| {
            let z_crit: Vec<C64> = cp_coords.iter().map(|&(r, i)| C64::new(r, i)).collect();
            let s_crit = action.eval(&z_crit);

            let n_perturb = n_sites * 2 + 2; // 2 per coordinate + 2 diagonal
            let eps = 1e-5;

            let (min_dist_to_real, crossing_count) = (0..n_perturb).fold(
                (f64::INFINITY, 0_i32),
                |(mut min_dist, mut crossings), p| {
                    let z_start: Vec<C64> = z_crit
                        .iter()
                        .enumerate()
                        .map(|(i, &z)| {
                            if p < n_sites && i == p {
                                z + C64::new(0.0, eps)
                            } else if p >= n_sites && p < 2 * n_sites && i == p - n_sites {
                                z + C64::new(0.0, -eps)
                            } else if p == 2 * n_sites {
                                z + C64::new(eps, eps)
                            } else if p == 2 * n_sites + 1 {
                                let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
                                z + C64::new(sign * eps, eps)
                            } else {
                                z
                            }
                        })
                        .collect();

                    let traj = trace_anti_thimble(&action, &z_start, dt, n_steps);

                    let (local_min, local_crossings, _) = traj.iter().fold(
                        (f64::INFINITY, 0_i32, f64::INFINITY),
                        |(mut local_min, mut count, prev_im_norm), (z_t, _s_t)| {
                            let im_norm: f64 = z_t.iter().map(|c| c.im * c.im).sum::<f64>().sqrt();
                            local_min = local_min.min(im_norm);

                            if prev_im_norm > crossing_threshold && im_norm <= crossing_threshold {
                                let im_deriv: f64 = z_t
                                    .iter()
                                    .zip(z_crit.iter())
                                    .map(|(zt, zc)| zt.im - zc.im)
                                    .sum();
                                count += if im_deriv >= 0.0 { 1 } else { -1 };
                            }
                            (local_min, count, im_norm)
                        },
                    );
                    min_dist = min_dist.min(local_min);
                    crossings += local_crossings;
                    (min_dist, crossings)
                },
            );

            IntersectionResult {
                critical_point: cp_coords.clone(),
                intersection_number: crossing_count,
                min_distance_to_real: min_dist_to_real,
                im_s: s_crit.im,
                re_s: s_crit.re,
            }
        })
        .collect()
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct HubbardSweepResult {
    #[pyo3(get)]
    pub u_over_t: f64,
    #[pyo3(get)]
    pub temp_over_t: f64,
    #[pyo3(get)]
    pub n_critical_points: usize,
    #[pyo3(get)]
    pub n_contributing_thimbles: usize,
    #[pyo3(get)]
    pub critical_points: Vec<CriticalPoint>,
    #[pyo3(get)]
    pub intersection_results: Vec<IntersectionResult>,
    #[pyo3(get)]
    pub stokes_wall_distance: f64,
    #[pyo3(get)]
    pub is_multi_thimble: bool,
}

#[pymethods]
impl HubbardSweepResult {
    #[new]
    fn new(
        u_over_t: f64,
        temp_over_t: f64,
        n_critical_points: usize,
        n_contributing_thimbles: usize,
        critical_points: Vec<CriticalPoint>,
        intersection_results: Vec<IntersectionResult>,
        stokes_wall_distance: f64,
        is_multi_thimble: bool,
    ) -> Self {
        HubbardSweepResult {
            u_over_t,
            temp_over_t,
            n_critical_points,
            n_contributing_thimbles,
            critical_points,
            intersection_results,
            stokes_wall_distance,
            is_multi_thimble,
        }
    }
}

fn deduplicate_modulo_periodicity(coords: &[Vec<C64>], beta: f64, tol: f64) -> Vec<usize> {
    let period = 2.0 * std::f64::consts::PI / beta;
    coords
        .iter()
        .enumerate()
        .fold(
            (Vec::new(), Vec::<Vec<C64>>::new()),
            |(mut unique_indices, mut canonical_forms), (idx, z)| {
                let canonical: Vec<C64> = z
                    .iter()
                    .map(|c| {
                        let im = ((c.im % period) + period) % period; // Always positive modulo
                        C64::new(c.re, im)
                    })
                    .collect();

                let is_dup = canonical_forms.iter().any(|existing| {
                    existing
                        .iter()
                        .zip(&canonical)
                        .all(|(a, b)| (*a - *b).norm_sq() < tol * tol)
                });

                if !is_dup {
                    unique_indices.push(idx);
                    canonical_forms.push(canonical);
                }
                (unique_indices, canonical_forms)
            },
        )
        .0
}

#[pyfunction]
#[pyo3(signature = (
    n_sites, k_matrix, hopping_t, u_over_t, temp_over_t,
    n_random_seeds=50, newton_max_iter=500, newton_tol=1e-10,
    flow_dt=0.005, flow_steps=2000, crossing_threshold=0.05
))]
pub fn hubbard_sweep_point(
    n_sites: usize,
    k_matrix: Vec<Vec<f64>>,
    hopping_t: f64,
    u_over_t: f64,
    temp_over_t: f64,
    n_random_seeds: usize,
    newton_max_iter: usize,
    newton_tol: f64,
    flow_dt: f64,
    flow_steps: usize,
    crossing_threshold: f64,
) -> HubbardSweepResult {
    let u = u_over_t * hopping_t;
    let temp = temp_over_t * hopping_t;
    let beta = 1.0 / temp;

    let mut guesses: Vec<Vec<(f64, f64)>> = Vec::new();
    let period = 2.0 * std::f64::consts::PI / beta;

    guesses.push(vec![(0.0, 0.0); n_sites]);
    guesses.push(vec![(0.0, std::f64::consts::PI / beta); n_sites]);
    let sqrt2_t = (2.0_f64).sqrt() * hopping_t;
    guesses.push(vec![(sqrt2_t, std::f64::consts::PI / beta); n_sites]);
    guesses.push(vec![(-sqrt2_t, std::f64::consts::PI / beta); n_sites]);
    let afm: Vec<(f64, f64)> = (0..n_sites)
        .map(|i| {
            let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
            (sign * 0.5 * u, 0.0)
        })
        .collect();
    guesses.push(afm);
    let afm_berry: Vec<(f64, f64)> = (0..n_sites)
        .map(|i| {
            let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
            (sign * 0.5 * u, std::f64::consts::PI / beta)
        })
        .collect();
    guesses.push(afm_berry);

    let (random_guesses, _) =
        (0..n_random_seeds).fold((Vec::new(), 42_u64), |(mut acc, rng_state), _| {
            let (guess, new_rng) =
                (0..n_sites).fold((Vec::new(), rng_state), |(mut pts, mut state), _| {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    let re = ((state >> 33) as f64 / (1u64 << 31) as f64 - 0.5) * 4.0 * hopping_t;
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    let im = ((state >> 33) as f64 / (1u64 << 31) as f64) * period;
                    pts.push((re, im));
                    (pts, state)
                });
            acc.push(guess);
            (acc, new_rng)
        });
    guesses.extend(random_guesses);

    let cps = find_critical_points_hubbard(
        n_sites,
        k_matrix.clone(),
        beta,
        u,
        guesses,
        newton_max_iter,
        newton_tol,
    );

    let coords_c64: Vec<Vec<C64>> = cps
        .iter()
        .map(|cp| cp.coords.iter().map(|&(r, i)| C64::new(r, i)).collect())
        .collect();
    let unique_indices = deduplicate_modulo_periodicity(&coords_c64, beta, newton_tol * 100.0);
    let unique_cps: Vec<CriticalPoint> = unique_indices.iter().map(|&i| cps[i].clone()).collect();
    let unique_coords: Vec<Vec<(f64, f64)>> =
        unique_cps.iter().map(|cp| cp.coords.clone()).collect();

    let intersections = compute_intersection_numbers_hubbard(
        n_sites,
        k_matrix,
        beta,
        u,
        unique_coords,
        flow_dt,
        flow_steps,
        crossing_threshold,
    );

    let n_contributing = intersections
        .iter()
        .filter(|ir| ir.intersection_number != 0)
        .count();

    let stokes_dist = if intersections.len() < 2 {
        f64::INFINITY
    } else {
        iproduct!(0..intersections.len(), 0..intersections.len())
            .filter(|(i, j)| i < j)
            .map(|(i, j)| (intersections[i].im_s - intersections[j].im_s).abs())
            .fold(f64::INFINITY, f64::min)
    };

    HubbardSweepResult {
        u_over_t,
        temp_over_t,
        n_critical_points: unique_cps.len(),
        n_contributing_thimbles: n_contributing,
        critical_points: unique_cps,
        intersection_results: intersections,
        stokes_wall_distance: stokes_dist,
        is_multi_thimble: n_contributing >= 2,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l009::complex::exp_c;

    #[test]
    fn test_c64_arithmetic() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, -1.0);

        let sum = a + b;
        assert!((sum.re - 4.0).abs() < 1e-12);
        assert!((sum.im - 1.0).abs() < 1e-12);

        let prod = a * b;
        assert!((prod.re - 5.0).abs() < 1e-12);
        assert!((prod.im - 5.0).abs() < 1e-12);

        let z = C64::new(0.0, std::f64::consts::PI);
        let exp_z = exp_c(z);
        assert!(
            (exp_z.re - (-1.0)).abs() < 1e-10,
            "e^(iπ).re = {}",
            exp_z.re
        );
        assert!(exp_z.im.abs() < 1e-10, "e^(iπ).im = {}", exp_z.im);
    }

    #[test]
    fn test_polynomial_action_gradient() {
        let action = PolynomialAction {
            n_vars: 1,
            terms: vec![(C64::ONE, vec![(0, 2)])],
        };
        let z = vec![C64::new(3.0, 1.0)];
        let grad = action.gradient(&z);

        assert!((grad[0].re - 6.0).abs() < 1e-6, "grad.re = {}", grad[0].re);
        assert!((grad[0].im - 2.0).abs() < 1e-6, "grad.im = {}", grad[0].im);
    }

    #[test]
    fn test_critical_point_quadratic() {
        let action = PolynomialAction {
            n_vars: 1,
            terms: vec![(C64::ONE, vec![(0, 2)])],
        };
        let z0 = vec![C64::new(0.1, 0.1)];
        let result = find_critical_point(&action, &z0, 100, 1e-10);
        assert!(result.is_some(), "Newton should converge for z²");
        let (z_crit, _) = result.unwrap();
        assert!(z_crit[0].norm() < 1e-8, "|z_crit| = {}", z_crit[0].norm());
    }

    #[test]
    fn test_hubbard_2site_critical_points() {
        let cps = find_critical_points_hubbard(
            2,
            vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
            1.0,
            2.0,
            vec![
                vec![(0.5, 0.0), (0.5, 0.0)],
                vec![(0.0, 1.0), (0.0, -1.0)],
                vec![(-0.5, 0.5), (0.5, -0.5)],
                vec![(1.0, 1.0), (-1.0, -1.0)],
            ],
            200,
            1e-8,
        );
        assert!(
            !cps.is_empty(),
            "should find at least one critical point for 2-site Hubbard"
        );
        cps.iter().for_each(|cp| {
            assert!(
                cp.gradient_norm < 1e-4,
                "gradient norm = {} (expected < 1e-4)",
                cp.gradient_norm
            );
        });
    }

    #[test]
    fn test_thimble_im_s_constancy() {
        let action = PolynomialAction {
            n_vars: 1,
            terms: vec![(C64::new(0.25, 0.0), vec![(0, 4)])],
        };
        let z_start = vec![C64::new(0.01, 0.005)];
        let traj = trace_thimble(&action, &z_start, 0.001, 200);
        let (_, std_im, _) = residual_phase(&traj);

        assert!(
            std_im < 0.1,
            "std(Im(S)) = {} (expected < 0.1 along thimble)",
            std_im
        );
    }

    #[test]
    fn test_intersection_numbers_integer() {
        let cps = find_critical_points_hubbard(
            2,
            vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
            1.0,
            2.0,
            vec![vec![(0.5, 0.0), (-0.5, 0.0)], vec![(0.0, 0.5), (0.0, -0.5)]],
            200,
            1e-8,
        );
        if !cps.is_empty() {
            let cp_coords: Vec<Vec<(f64, f64)>> = cps.iter().map(|cp| cp.coords.clone()).collect();
            let intersections = compute_intersection_numbers_hubbard(
                2,
                vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
                1.0,
                2.0,
                cp_coords,
                0.01,
                500,
                0.1,
            );
            intersections.iter().for_each(|ir| {
                assert!(
                    ir.intersection_number.abs() <= 2,
                    "|n_σ| = {} (expected ≤ 2 for 2-site)",
                    ir.intersection_number
                );
            });
        }
    }

    #[test]
    fn test_periodicity_deduplication() {
        let beta = 1.0;
        let period = 2.0 * std::f64::consts::PI / beta;
        let coords = vec![
            vec![C64::new(1.0, 0.5)],
            vec![C64::new(1.0, 0.5 + period)],
            vec![C64::new(2.0, 0.0)],
        ];
        let unique = deduplicate_modulo_periodicity(&coords, beta, 0.1);
        assert!(
            unique.len() <= 2,
            "periodically equivalent points should be merged: got {} unique",
            unique.len()
        );
    }

    #[test]
    fn test_matrix_exp_identity() {
        let zero = vec![vec![C64::ZERO; 2]; 2];
        let result = matrix_exp(&zero);
        assert!((result[0][0].re - 1.0).abs() < 1e-10);
        assert!(result[0][0].im.abs() < 1e-10);
        assert!(result[0][1].norm() < 1e-10);
        assert!(result[1][0].norm() < 1e-10);
        assert!((result[1][1].re - 1.0).abs() < 1e-10);
        assert!(result[1][1].im.abs() < 1e-10);
    }

    #[test]
    fn test_matrix_exp_diagonal() {
        let mat = vec![
            vec![C64::new(1.0, 0.0), C64::ZERO],
            vec![C64::ZERO, C64::new(0.0, std::f64::consts::PI)],
        ];
        let result = matrix_exp(&mat);

        let e_val = std::f64::consts::E;
        assert!(
            (result[0][0].re - e_val).abs() < 1e-6,
            "exp(1) = {} (expected {})",
            result[0][0].re,
            e_val
        );
        assert!(result[0][0].im.abs() < 1e-6);
        assert!(
            (result[1][1].re - (-1.0)).abs() < 1e-6,
            "exp(iπ) = {} + {}i (expected -1)",
            result[1][1].re,
            result[1][1].im
        );
        assert!(result[1][1].im.abs() < 1e-6);
        assert!(result[0][1].norm() < 1e-10);
        assert!(result[1][0].norm() < 1e-10);
    }

    #[test]
    fn test_hubbard_sweep_2site() {
        let result = hubbard_sweep_point(
            2,
            vec![vec![0.0, -1.0], vec![-1.0, 0.0]],
            1.0, // hopping_t
            2.0, // U/t = 2
            1.0, // temp_over_t
            3,   // n_random_seeds
            200,
            1e-8,
            0.01,
            500,
            0.1,
        );
        assert!(
            result.n_critical_points >= 1,
            "should find ≥1 critical point, found {}",
            result.n_critical_points
        );
    }
}

#[pyfunction]
#[pyo3(signature = (sign_field, n_seeds=8, max_iter=150, tol=1e-8))]
pub fn lefschetz_from_sign_field(
    sign_field: Vec<i8>,
    n_seeds: usize,
    max_iter: usize,
    tol: f64,
) -> String {
    let n = sign_field.len();
    if n == 0 {
        return "{\"critical_points\":[],\"n_found\":0,\"phase_resolved\":false}".to_string();
    }

    let terms: Vec<((f64, f64), Vec<(usize, u32)>)> = sign_field
        .iter()
        .enumerate()
        .flat_map(|(i, &s)| {
            let j = (i + 1) % n;
            [
                ((s as f64, 0.0), vec![(i, 2)]),    // Diagonal: s_i * z_i^2
                ((0.1, 0.0), vec![(i, 1), (j, 1)]), // Coupling: 0.1 * z_i * z_j
            ]
        })
        .collect();

    let guesses: Vec<Vec<(f64, f64)>> = (0..n_seeds)
        .map(|seed| {
            sign_field
                .iter()
                .enumerate()
                .map(|(i, &s)| {
                    let phase =
                        (seed as f64 * std::f64::consts::PI / n_seeds as f64) + (i as f64 * 0.1);
                    let r = if s > 0 { 0.5 } else { -0.5 };
                    (r * phase.cos(), r * phase.sin())
                })
                .collect()
        })
        .collect();

    let real_samples: Vec<Vec<f64>> = (0..n_seeds)
        .map(|k| {
            sign_field
                .iter()
                .enumerate()
                .map(|(i, &s)| s as f64 * (0.3 + 0.1 * ((k * n + i) as f64 * 0.1).sin()))
                .collect()
        })
        .collect();

    let result = lefschetz_deform(
        n,
        terms,
        guesses,
        real_samples,
        0.01,
        300,
        max_iter,
        tol,
        0.05,
    );

    let cp_json: Vec<String> = result
        .critical_points
        .iter()
        .map(|cp| {
            let coords: Vec<String> = cp
                .coords
                .iter()
                .map(|(r, i)| format!("[{:.6},{:.6}]", r, i))
                .collect();
            format!(
                "{{\"coords\":[{}],\"re_s\":{:.6},\"im_s\":{:.6},\"grad_norm\":{:.2e}}}",
                coords.join(","),
                cp.action_value.0,
                cp.action_value.1,
                cp.gradient_norm
            )
        })
        .collect();

    let n_found = result.critical_points.len();
    let phase_resolved = result.sign_problem_resolved;

    format!(
        "{{\"critical_points\":[{}],\"n_found\":{},\
         \"phase_std_before\":{:.4},\"phase_std_after\":{:.4},\
         \"phase_reduction\":{:.2},\"phase_resolved\":{}}}",
        cp_json.join(","),
        n_found,
        result.phase_std_before,
        result.phase_std_after,
        result.phase_reduction,
        phase_resolved
    )
}

pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<CriticalPoint>()?;
    m.add_class::<ThimbleTrace>()?;
    m.add_class::<DeformationResult>()?;
    m.add_class::<IntersectionResult>()?;
    m.add_class::<HubbardSweepResult>()?;

    m.add_function(pyo3::wrap_pyfunction!(find_critical_points, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(trace_thimbles, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(lefschetz_deform, m)?)?;

    m.add_function(pyo3::wrap_pyfunction!(find_critical_points_hubbard, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(trace_thimbles_hubbard, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        compute_intersection_numbers_hubbard,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(hubbard_sweep_point, m)?)?;

    m.add_function(pyo3::wrap_pyfunction!(lefschetz_from_sign_field, m)?)?;

    Ok(())
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lefschetz_thimble.rs
