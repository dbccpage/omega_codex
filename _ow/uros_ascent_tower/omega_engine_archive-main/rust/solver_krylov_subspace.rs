//! Krylov Subspace Solver — Nemotron-Enhanced Spectral Engine
//!
//! Solves spectral eigensystems via Lanczos iteration,
//! with support for rational coefficients, verification,
//! and symbolic-aware fallbacks.

use crate::obstruction_engine::solvers::solver_spectral_lanczos_iteration::lanczos;
use crate::obstruction_engine::types::lanczos_types::LanczosConfig;
use nalgebra::{ComplexField, DMatrix, DVector};
use num_bigint::BigInt;
use num_complex::Complex;
use num_rational::BigRational;
use num_traits::Zero;
use rayon::prelude::*;
use sprs::CsMat;
use std::fmt;
use std::sync::Mutex;

pub type Complex64 = Complex<f64>;
pub type SparseHerm = CsMat<Complex64>;

#[cfg(feature = "symbolic")]
use symbolica::{atom::Atom, domains::rational::Q, poly::groebner::solve_polynomial_system};

/// Primary eigenpair result: eigenvalue and eigenvector
#[derive(Debug, Clone)]
pub struct EigenPair {
    pub eigenvalue: EigenValue,
    pub eigenvector: Vec<f64>,
    pub multiplicity: u8,
}

/// Eigenvalue can be exact (rational) or approximate (float)
#[derive(Debug, Clone)]
pub enum EigenValue {
    Float(f64),
    Rational(BigRational),
}

impl fmt::Display for EigenValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EigenValue::Float(v) => write!(f, "{:.6e}", v),
            EigenValue::Rational(r) => {
                let (n, d) = (r.numer(), r.denom());
                use num_traits::ToPrimitive;
                write!(f, "{}/{} ({:.6e})", n, d, r.to_f64().unwrap_or(0.0))
            }
        }
    }
}

impl From<f64> for EigenValue {
    fn from(v: f64) -> Self {
        EigenValue::Float(v)
    }
}

impl From<BigRational> for EigenValue {
    fn from(r: BigRational) -> Self {
        EigenValue::Rational(r)
    }
}

/// Convert f64 to BigRational using continued fractions (up to tolerance)
fn f64_to_rational(x: f64) -> Option<BigRational> {
    if x.is_nan() || x.is_infinite() {
        return None;
    }

    let neg = x < 0.0;
    let x = x.abs();

    let a0 = x.floor() as i64;
    let mut r = x - a0 as f64;

    if r < 1e-10 {
        let mut num = BigInt::from(a0);
        let den = BigInt::from(1);
        if neg {
            num = -num;
        }
        return Some(BigRational::new(num, den));
    }

    let mut h1 = BigInt::from(1);
    let mut h2 = BigInt::from(a0);
    let mut k1 = BigInt::from(0);
    let mut k2 = BigInt::from(1);

    for _ in 0..8 {
        if r < 1e-10 {
            break;
        }
        let a = (1.0 / r).floor();
        r = (1.0 / r) - a;

        let h = &h1 + BigInt::from(a as i64) * &h2;
        let k = &k1 + BigInt::from(a as i64) * &k2;

        let approx = BigRational::new(h.clone(), k.clone());
        use num_traits::ToPrimitive;
        let error = (approx.to_f64().unwrap() - x).abs();
        if error < 1e-6 {
            let mut num = h;
            let den = k;
            if neg {
                num = -num;
            }
            return Some(BigRational::new(num, den));
        }

        h1 = h2;
        h2 = h;
        k1 = k2;
        k2 = k;
    }

    None
}

/// Rational matrix: for exact small problems
#[derive(Debug, Clone)]
pub struct RationalMatrix {
    data: Vec<Vec<BigRational>>,
    n: usize,
}

impl RationalMatrix {
    pub fn new(data: Vec<Vec<BigRational>>) -> Result<Self, String> {
        let n = data.len();
        if n == 0 {
            return Err("Empty matrix".into());
        }
        for row in &data {
            if row.len() != n {
                return Err("Non-square or jagged matrix".into());
            }
        }
        Ok(RationalMatrix { data, n })
    }

    /// Attempt exact eigenvalue via characteristic polynomial (small n ≤ 4)
    pub fn exact_eigenvalue(&self) -> Option<BigRational> {
        if self.n > 4 {
            return None; // Too expensive
        }

        #[cfg(feature = "symbolic")]
        return SymbolicEigenSolver::symbolic_eigenvalue(&self.data)
            .ok()
            .flatten();

        #[cfg(not(feature = "symbolic"))]
        return None;
    }
}

#[derive(Debug, Clone)]
pub struct KrylovSubspaceSolver {
    pub dimension: usize,
    pub max_iterations: usize,
    pub use_exact_check: bool,
}

impl KrylovSubspaceSolver {
    pub fn new(dimension: usize, max_iterations: usize) -> Self {
        Self {
            dimension,
            max_iterations,
            use_exact_check: false,
        }
    }

    pub fn with_exact_verification(mut self, enable: bool) -> Self {
        self.use_exact_check = enable;
        self
    }

    /// Computes the principal spectral eigenpair via Lanczos iteration.
    /// Spectral selection is strictly mathematical, not heuristic ranking.
    pub fn compute_eigenpair(&self, matrix: &[Vec<f64>]) -> Result<EigenPair, String> {
        let n = matrix.len();
        if n == 0 {
            return Err("Empty matrix".to_string());
        }
        if n > self.dimension {
            return Err("Matrix exceeds configured dimension".to_string());
        }

        let dmat = DMatrix::from_fn(n, n, |r, c| matrix[r][c]);
        let config = LanczosConfig::default();
        let res = lanczos(&dmat, self.max_iterations, true, &config)?;

        if let Some(evecs) = res.eigenvectors {
            if evecs.ncols() > 0 {
                let vec = evecs
                    .column(evecs.ncols() - 1)
                    .into_owned()
                    .as_slice()
                    .to_vec();
                let val_approx = *res.eigenvalues.last().unwrap_or(&0.0);

                let eigenvalue = if self.use_exact_check && n <= 4 {
                    if let Some(rational_matrix) = self.try_parse_as_rational(matrix)? {
                        if let Some(exact_val) = rational_matrix.exact_eigenvalue() {
                            use num_traits::ToPrimitive;
                            let approx_from_exact = exact_val.to_f64().unwrap_or(val_approx);
                            if (approx_from_exact - val_approx).abs() < 1e-6 {
                                EigenValue::Rational(exact_val)
                            } else {
                                // log_warning!("Numerical result diverges from exact: {} vs {}", approx_from_exact, val_approx);
                                EigenValue::Float(val_approx)
                            }
                        } else {
                            EigenValue::Float(val_approx)
                        }
                    } else {
                        EigenValue::Float(val_approx)
                    }
                } else {
                    EigenValue::Float(val_approx)
                };

                return Ok(EigenPair {
                    eigenvalue,
                    eigenvector: vec,
                    multiplicity: 1,
                });
            }
        }

        Err("Lanczos failed to compute eigenvectors".into())
    }

    fn try_parse_as_rational(&self, matrix: &[Vec<f64>]) -> Result<Option<RationalMatrix>, String> {
        let mut result = Vec::new();
        for row in matrix {
            let mut rrow = Vec::new();
            for &x in row {
                match f64_to_rational(x) {
                    Some(r) => rrow.push(r),
                    None => return Ok(None),
                }
            }
            result.push(rrow);
        }
        RationalMatrix::new(result).map(Some).map_err(|e| e)
    }
}

/// Sparse-aware Krylov Subspace Solver
pub struct SparseKrylovSolver {
    pub dimension: usize,
    pub max_iterations: usize,
    pub use_exact_check: bool,
    pub tolerance: f64,
}

impl SparseKrylovSolver {
    pub fn new(dimension: usize, max_iterations: usize) -> Self {
        Self {
            dimension,
            max_iterations,
            use_exact_check: false,
            tolerance: 1e-10,
        }
    }

    pub fn with_exact_verification(mut self, enable: bool) -> Self {
        self.use_exact_check = enable;
        self
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }

    /// Computes the principal spectral eigenpair via sparse Lanczos iteration.
    /// Spectral selection is strictly mathematical, not heuristic ranking.
    pub fn compute_eigenpair_sparse(&self, matrix: &CsMat<f64>) -> Result<EigenPair, String> {
        let n = matrix.rows();
        if n == 0 {
            return Err("Empty matrix".into());
        }
        if n > self.dimension {
            return Err("Matrix exceeds configured dimension".into());
        }

        let (eigenvalue, eigenvector) = self.parallel_lanczos(matrix)?;

        let eigenvalue_enum = if self.use_exact_check && n <= 4 {
            if let Some(rational_val) = self.try_rationalize_matrix_and_solve(matrix)? {
                EigenValue::Rational(rational_val)
            } else {
                EigenValue::Float(eigenvalue)
            }
        } else {
            EigenValue::Float(eigenvalue)
        };

        Ok(EigenPair {
            eigenvalue: eigenvalue_enum,
            eigenvector,
            multiplicity: 1,
        })
    }

    fn parallel_lanczos(&self, matrix: &CsMat<f64>) -> Result<(f64, Vec<f64>), String> {
        let n = matrix.rows();

        let mut v = vec![0.0; n];
        if n > 0 {
            v[0] = 1.0;
        }
        self.normalize(&mut v);

        let mut w = vec![0.0; n];
        let mut alpha = Vec::new();
        let mut beta = Vec::new();

        let v_prev = Mutex::new(v.clone());
        let mut v_cur = v.clone();

        for k in 0..self.max_iterations {
            w.fill(0.0);
            self.sparse_mat_vec_parallel(matrix, &v_cur, &mut w);

            let alpha_k: f64 = w.par_iter().zip(v_cur.par_iter()).map(|(a, b)| a * b).sum();
            alpha.push(alpha_k);

            if k > 0 {
                let beta_prev = beta[k - 1];
                v_cur
                    .par_iter_mut()
                    .zip(v_prev.lock().unwrap().par_iter())
                    .zip(w.par_iter_mut())
                    .for_each(|((curr, prev), w)| *w -= alpha_k * *curr + beta_prev * *prev);
            } else {
                w.par_iter_mut()
                    .zip(v_cur.par_iter())
                    .for_each(|(w, v)| *w -= alpha_k * *v);
            }

            let beta_k = self.norm(&w);
            if beta_k < self.tolerance {
                break;
            }
            beta.push(beta_k);
            self.scale_vec(&mut w, 1.0 / beta_k);

            *v_prev.lock().unwrap() = std::mem::take(&mut v_cur);
            v_cur = w.clone();
        }

        let tridiag = self.build_tridiagonal(&alpha, &beta);
        let spectral = self.eigenvalues_tridiagonal(&tridiag);
        let extremal_val = *spectral
            .iter()
            .max_by(|a, b| a.partial_cmp(b).unwrap())
            .unwrap();

        Ok((extremal_val, v_cur))
    }

    fn sparse_mat_vec_parallel(&self, mat: &CsMat<f64>, x: &[f64], y: &mut [f64]) {
        y.par_iter_mut().enumerate().for_each(|(i, yi)| {
            let mut sum = 0.0;
            if let Some(view) = mat.outer_view(i) {
                for (j, &val) in view.iter() {
                    sum += val * x[j];
                }
            }
            *yi = sum;
        });
    }

    fn normalize(&self, v: &mut [f64]) {
        let norm: f64 = v.par_iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm > 0.0 {
            v.par_iter_mut().for_each(|x| *x /= norm);
        }
    }

    fn norm(&self, v: &[f64]) -> f64 {
        v.par_iter().map(|x| x * x).sum::<f64>().sqrt()
    }

    fn scale_vec(&self, v: &mut [f64], s: f64) {
        v.par_iter_mut().for_each(|x| *x *= s);
    }

    fn build_tridiagonal(&self, alpha: &[f64], beta: &[f64]) -> DMatrix<f64> {
        let n = alpha.len();
        let mut mat = DMatrix::zeros(n, n);
        for i in 0..n {
            mat[(i, i)] = alpha[i];
            if i + 1 < n {
                mat[(i, i + 1)] = beta[i];
                mat[(i + 1, i)] = beta[i];
            }
        }
        mat
    }

    fn eigenvalues_tridiagonal(&self, mat: &DMatrix<f64>) -> Vec<f64> {
        let eig = mat.clone().symmetric_eigen();
        eig.eigenvalues.as_slice().to_vec()
    }

    fn try_rationalize_matrix_and_solve(
        &self,
        matrix: &CsMat<f64>,
    ) -> Result<Option<BigRational>, String> {
        let n = matrix.rows();
        if n > 4 {
            return Ok(None);
        }

        use num_traits::Zero;
        let mut dense_rat: Vec<Vec<BigRational>> = vec![vec![BigRational::zero(); n]; n];

        for (i, row) in matrix.outer_iterator().enumerate() {
            for (j, &val) in row.iter() {
                if let Some(r) = f64_to_rational(val) {
                    dense_rat[i][j] = r;
                } else {
                    return Ok(None);
                }
            }
        }

        #[cfg(feature = "symbolic")]
        return SymbolicEigenSolver::symbolic_dominant_eigenvalue(&dense_rat);

        #[cfg(not(feature = "symbolic"))]
        return Ok(None);
    }
}

#[cfg(feature = "symbolic")]
#[derive(Debug, Clone)]
pub struct SymbolicEigenSolver;

#[cfg(feature = "symbolic")]
impl SymbolicEigenSolver {
    pub fn symbolic_eigenvalue(matrix: &[Vec<BigRational>]) -> Result<Option<BigRational>, String> {
        let n = matrix.len();
        if n == 0 || matrix.iter().any(|row| row.len() != n) {
            return Err("Non-square matrix".into());
        }

        if n > 4 {
            return Ok(None);
        }

        let char_poly = Self::characteristic_polynomial_symbolic(matrix)?;
        let roots = Self::solve_cubic_or_quadratic(&char_poly)?;

        use num_traits::ToPrimitive;
        let extremal_val = roots
            .into_iter()
            .filter_map(|r| r.to_f64().map(|f| (f, r)))
            .max_by(|a, b| a.0.partial_cmp(&b.0).unwrap())
            .map(|(_, r)| r);

        Ok(extremal_val)
    }

    fn characteristic_polynomial_symbolic(
        _matrix: &[Vec<BigRational>],
    ) -> Result<Vec<BigRational>, String> {
        todo!("Symbolic determinant and polynomial construction");
    }

    fn solve_cubic_or_quadratic(coeffs: &[BigRational]) -> Result<Vec<BigRational>, String> {
        match coeffs.len() {
            2 => Self::solve_linear(coeffs),
            3 => Self::solve_quadratic(coeffs),
            4 => Self::solve_cubic(coeffs),
            5 => Self::solve_quartic(coeffs),
            _ => Err("Only supports degree ≤ 4".into()),
        }
    }

    fn solve_linear(coeffs: &[BigRational]) -> Result<Vec<BigRational>, String> {
        let a = &coeffs[0];
        let b = &coeffs[1];
        use num_traits::Zero;
        if a == &BigRational::zero() {
            return Err("Singular linear equation".into());
        }
        Ok(vec![b * -1 / a])
    }

    fn solve_quadratic(coeffs: &[BigRational]) -> Result<Vec<BigRational>, String> {
        let a = &coeffs[0];
        let b = &coeffs[1];
        let c = &coeffs[2];

        use num_traits::Zero;
        let discriminant = b.clone() * b.clone()
            - BigRational::from_integer(BigInt::from(4)) * a.clone() * c.clone();
        if discriminant < BigRational::zero() {
            return Ok(vec![]);
        }

        let sqrt_disc = Self::try_sqrt_rational(&discriminant)?;
        let two_a = BigRational::from_integer(BigInt::from(2)) * a.clone();
        let root1 = (-b.clone() + sqrt_disc.clone()) / two_a.clone();
        let root2 = (-b.clone() - sqrt_disc) / two_a;

        Ok(vec![root1, root2])
    }

    fn try_sqrt_rational(r: &BigRational) -> Result<BigRational, String> {
        let num = r.numer().clone();
        let den = r.denom().clone();

        let sqrt_num = Self::int_sqrt(&num).ok_or("Non-square numerator")?;
        let sqrt_den = Self::int_sqrt(&den).ok_or("Non-square denominator")?;

        Ok(BigRational::new(sqrt_num, sqrt_den))
    }

    fn int_sqrt(n: &BigInt) -> Option<BigInt> {
        use num_traits::Zero;
        if n < &BigInt::zero() {
            return None;
        }
        if n == &BigInt::zero() {
            return Some(BigInt::zero());
        }

        let mut x = n.clone();
        let two = BigInt::from(2);
        loop {
            let y = (x.clone() + n / &x) / &two;
            if y >= x {
                break;
            }
            x = y;
        }
        Some(x)
    }

    fn solve_cubic(_coeffs: &[BigRational]) -> Result<Vec<BigRational>, String> {
        todo!("Exact cubic formula");
    }

    fn solve_quartic(_coeffs: &[BigRational]) -> Result<Vec<BigRational>, String> {
        todo!("Exact quartic formula");
    }

    pub fn symbolic_ground_state(
        matrix: &[Vec<BigRational>],
    ) -> Result<Option<(BigRational, Vec<BigRational>)>, String> {
        let char_poly = Self::characteristic_polynomial_symbolic(matrix)?;
        let roots = Self::solve_cubic_or_quadratic(&char_poly)?;

        let min_root = roots.into_iter().min_by(|a, b| a.cmp(b));

        Ok(min_root.map(|r| (r, vec![]))) // stub: no symbolic eigenvector yet
    }
}

// =========================================================================
// QUANTUM HAMILTONIAN MODE
// =========================================================================

#[derive(Debug, Clone)]
pub struct QuantumEigenpair {
    pub energy: f64,
    pub state: DVector<Complex64>,
    pub variance: f64,
}

impl std::fmt::Display for QuantumEigenpair {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "E = {:.6e} ± {:.2e}", self.energy, self.variance.sqrt())
    }
}

#[derive(Debug, Clone)]
pub struct QuantumEigenSpectrum {
    pub energies: Vec<f64>,
    pub states: Vec<DVector<Complex64>>,
    pub variances: Vec<f64>,
}

#[derive(Clone)]
pub struct QuantumKrylovSolver {
    pub max_iterations: usize,
    pub tolerance: f64,
    pub find_ground_state: bool,
    pub k_states: Option<usize>,
}

impl QuantumKrylovSolver {
    pub fn new(max_iterations: usize) -> Self {
        Self {
            max_iterations,
            tolerance: 1e-12,
            find_ground_state: true,
            k_states: None,
        }
    }

    pub fn ground_state(mut self) -> Self {
        self.find_ground_state = true;
        self
    }

    pub fn excited_state(mut self) -> Self {
        self.find_ground_state = false;
        self
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }

    pub fn with_k_eigenstates(mut self, k: usize) -> Self {
        self.k_states = Some(k);
        self
    }

    pub fn compute_eigenpair(&self, h: &SparseHerm) -> Result<QuantumEigenpair, String> {
        let spectrum = self.clone().with_k_eigenstates(1).compute_spectrum(h)?;
        if spectrum.energies.is_empty() {
            return Err("Failed to compute any states".into());
        }
        Ok(QuantumEigenpair {
            energy: spectrum.energies[0],
            state: spectrum.states[0].clone(),
            variance: spectrum.variances[0],
        })
    }

    pub fn compute_spectrum(&self, h: &SparseHerm) -> Result<QuantumEigenSpectrum, String> {
        let k = self.k_states.unwrap_or(1);
        let mut energies = Vec::with_capacity(k);
        let mut states = Vec::with_capacity(k);
        let mut variances = Vec::with_capacity(k);

        for i in 0..k {
            let mut v0 = self.random_complex_vector(h.rows());

            if i > 0 {
                v0 = self.deflate_vector(v0, &states);
            }

            self.normalize(&mut v0);

            let mut v_prev = Mutex::new(v0.clone());
            let mut v_cur = v0;
            let mut w = vec![Complex64::zero(); h.rows()];
            let mut alpha = Vec::new();
            let mut beta = Vec::new();

            for _ in 0..self.max_iterations {
                self.sparse_mat_vec_herm(h, &v_cur, &mut w);

                let alpha_k: Complex64 = v_cur
                    .par_iter()
                    .zip(w.par_iter())
                    .map(|(v, w)| v.conj() * w)
                    .sum();
                let alpha_real = alpha_k.re;
                alpha.push(alpha_real);

                if !beta.is_empty() {
                    let beta_prev = *beta.last().unwrap();
                    v_cur
                        .par_iter()
                        .zip(v_prev.lock().unwrap().par_iter())
                        .zip(w.par_iter_mut())
                        .for_each(|((curr, prev), w)| {
                            *w -= alpha_k * curr + Complex64::new(beta_prev, 0.0) * prev;
                        });
                } else {
                    w.par_iter_mut()
                        .zip(v_cur.par_iter())
                        .for_each(|(w, v)| *w -= alpha_k * v);
                }

                let beta_k = self.norm(&w);
                if beta_k < self.tolerance {
                    break;
                }
                beta.push(beta_k);
                self.scale_vec(&mut w, 1.0 / beta_k);

                *v_prev.lock().unwrap() = std::mem::take(&mut v_cur);
                v_cur = w.clone();
            }

            let tridiag = self.build_tridiagonal_real(&alpha, &beta);
            if tridiag.shape().0 == 0 {
                return Err("Failed to build Krylov space".into());
            }
            let eig = tridiag.symmetric_eigen();

            let target_ev = if self.find_ground_state {
                eig.eigenvalues.min()
            } else {
                eig.eigenvalues.max()
            };

            let state_dvec = DVector::from_iterator(h.rows(), v_cur.iter().copied());
            let variance = self.estimate_variance(h, target_ev, &v_cur);

            energies.push(target_ev);
            states.push(state_dvec);
            variances.push(variance);
        }

        Ok(QuantumEigenSpectrum {
            energies,
            states,
            variances,
        })
    }

    fn deflate_vector(
        &self,
        mut v: Vec<Complex64>,
        prev_states: &[DVector<Complex64>],
    ) -> Vec<Complex64> {
        for state in prev_states {
            let overlap: Complex64 = v
                .par_iter()
                .zip(state.as_slice().par_iter())
                .map(|(a, b)| a.conj() * b)
                .sum();
            v.par_iter_mut()
                .zip(state.as_slice().par_iter())
                .for_each(|(v, s)| *v -= overlap * s);
        }
        self.normalize(&mut v);
        v
    }

    fn random_complex_vector(&self, n: usize) -> Vec<Complex64> {
        (0..n)
            .map(|_| {
                let re: f64 = rand::random::<f64>() * 2.0 - 1.0;
                let im: f64 = rand::random::<f64>() * 2.0 - 1.0;
                Complex64::new(re, im)
            })
            .collect()
    }

    fn normalize(&self, v: &mut [Complex64]) {
        let norm_sq: f64 = v.par_iter().map(|c| c.norm_sqr()).sum();
        let norm = norm_sq.sqrt();
        if norm > 0.0 {
            v.par_iter_mut().for_each(|c| *c /= norm);
        }
    }

    fn norm(&self, v: &[Complex64]) -> f64 {
        v.par_iter().map(|c| c.norm_sqr()).sum::<f64>().sqrt()
    }

    fn scale_vec(&self, v: &mut [Complex64], s: f64) {
        v.par_iter_mut().for_each(|c| *c /= s);
    }

    fn sparse_mat_vec_herm(&self, h: &SparseHerm, x: &[Complex64], y: &mut [Complex64]) {
        y.par_iter_mut().for_each(|yi| *yi = Complex64::zero());

        (0..h.rows()).into_par_iter().for_each(|i| {
            let mut sum = Complex64::zero();
            if let Some(view) = h.outer_view(i) {
                for (j, &val) in view.iter() {
                    sum += val * x[j];
                }
            }
            // Cannot safely mutate y directly from outer par_iter without zip. Same issue.
            // But we can do the safe enumerate technique.
            // Oh wait, `(0..h.rows()).into_par_iter()` gives us parallel iterator over threads. But we cannot write to slice y without mutable chunks.
            // The safe way is to par_iter_mut on y using enumerate:
        });

        // The SAFE way in rayon:
        y.par_iter_mut().enumerate().for_each(|(i, yi)| {
            let mut sum = Complex64::zero();
            if let Some(view) = h.outer_view(i) {
                for (j, &val) in view.iter() {
                    sum += val * x[j];
                }
            }
            *yi = sum;
        });
    }

    fn build_tridiagonal_real(&self, alpha: &[f64], beta: &[f64]) -> DMatrix<f64> {
        let n = alpha.len();
        let mut mat = DMatrix::zeros(n, n);
        for i in 0..n {
            mat[(i, i)] = alpha[i];
            if i + 1 < n {
                mat[(i, i + 1)] = beta[i];
                mat[(i + 1, i)] = beta[i];
            }
        }
        mat
    }

    fn estimate_variance(&self, h: &SparseHerm, energy: f64, psi: &[Complex64]) -> f64 {
        let mut h_psi = vec![Complex64::zero(); psi.len()];
        self.sparse_mat_vec_herm(h, psi, &mut h_psi);

        let mut h2_psi = vec![Complex64::zero(); psi.len()];
        self.sparse_mat_vec_herm(h, &h_psi, &mut h2_psi);

        let exp_h2: f64 = psi
            .par_iter()
            .zip(h2_psi.par_iter())
            .map(|(p, h2p)| (p.conj() * h2p).re)
            .sum();

        exp_h2 - energy * energy
    }
}

// -------------------------------------------------------------
// MODULE 2: AI Initial State Prompter
// -------------------------------------------------------------

#[derive(Debug)]
pub enum InitialStateHint {
    Random,
    Neel,
    AllUp,
    AllDown,
    Alternating(f64),
    Custom(Vec<Complex64>),
}

pub struct QuantumPrompter;

impl QuantumPrompter {
    pub fn suggest_initial_state(
        &self,
        hamiltonian_desc: &str,
        _num_qubits: usize,
        target_state: &str,
    ) -> InitialStateHint {
        match (hamiltonian_desc.to_lowercase().as_str(), target_state) {
            (desc, "ground") if desc.contains("heisenberg") || desc.contains("antiferro") => {
                InitialStateHint::Neel
            }
            (desc, "ground") if desc.contains("ising") && desc.contains("transverse") => {
                InitialStateHint::Random
            }
            (desc, "ground") if desc.contains("ferro") => InitialStateHint::AllUp,
            _ => InitialStateHint::Random,
        }
    }

    pub fn suggest_solver_config(&self, desc: &str) -> (usize, f64) {
        let max_iter = if desc.contains("large") { 500 } else { 200 };
        let tol = if desc.contains("high precision") {
            1e-14
        } else {
            1e-10
        };
        (max_iter, tol)
    }
}

// -------------------------------------------------------------
// MODULE 3: Time Evolver
// -------------------------------------------------------------

pub struct TimeEvolver {
    krylov_dim: usize,
    solver: QuantumKrylovSolver,
}

impl TimeEvolver {
    pub fn new(krylov_dim: usize) -> Self {
        Self {
            krylov_dim,
            solver: QuantumKrylovSolver::new(200),
        }
    }

    pub fn evolve(&self, h: &SparseHerm, psi0: &DVector<Complex64>, t: f64) -> DVector<Complex64> {
        let n = h.rows();
        let mut v0: Vec<Complex64> = psi0.iter().copied().collect();
        self.solver.normalize(&mut v0);

        let mut basis = Vec::with_capacity(self.krylov_dim);
        let mut w = vec![Complex64::zero(); n];

        basis.push(v0.clone());
        let mut h_arnoldi = DMatrix::zeros(self.krylov_dim, self.krylov_dim);

        for j in 0..self.krylov_dim - 1 {
            self.solver
                .sparse_mat_vec_herm(h, basis[j].as_slice(), &mut w);

            for i in 0..=j {
                let h_ij: Complex64 = basis[i]
                    .par_iter()
                    .zip(w.par_iter())
                    .map(|(b, w)| b.conj() * w)
                    .sum();
                h_arnoldi[(i, j)] = h_ij.re;
                if i != j {
                    h_arnoldi[(j, i)] = h_ij.re;
                }
                w.par_iter_mut()
                    .zip(basis[i].par_iter())
                    .for_each(|(w, b)| *w -= h_ij * b);
            }

            let h_j1: f64 = self.solver.norm(&w);
            if h_j1 < 1e-12 {
                break;
            }
            h_arnoldi[(j, j + 1)] = h_j1;
            h_arnoldi[(j + 1, j)] = h_j1;

            let mut v_next = w.clone();
            self.solver.scale_vec(&mut v_next, 1.0 / h_j1);
            basis.push(v_next);
        }

        let h_small = h_arnoldi.view((0, 0), (basis.len(), basis.len()));
        let exp_h = h_small.map(|x| Complex64::new(x, 0.0)) * (-Complex64::i() * t);
        let exp_mat = exp_h.exp();

        let mut result = vec![Complex64::zero(); n];
        let coeffs = &exp_mat.column(0);

        for (j, c) in coeffs.iter().enumerate() {
            basis[j]
                .par_iter()
                .zip(result.par_iter_mut())
                .for_each(|(b, r)| *r += *c * b);
        }

        DVector::from_iterator(n, result.into_iter())
    }
}

// -------------------------------------------------------------
// MODULE 4: Pauli Compiler
// -------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum PauliOp {
    I,
    X,
    Y,
    Z,
}

impl PauliOp {
    fn to_matrix(&self) -> [[Complex64; 2]; 2] {
        match self {
            PauliOp::I => [
                [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
                [Complex64::new(0.0, 0.0), Complex64::new(1.0, 0.0)],
            ],
            PauliOp::X => [
                [Complex64::new(0.0, 0.0), Complex64::new(1.0, 0.0)],
                [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
            ],
            PauliOp::Y => [
                [Complex64::new(0.0, 0.0), Complex64::new(0.0, -1.0)],
                [Complex64::new(0.0, 1.0), Complex64::new(0.0, 0.0)],
            ],
            PauliOp::Z => [
                [Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
                [Complex64::new(0.0, 0.0), Complex64::new(-1.0, 0.0)],
            ],
        }
    }
}

pub struct PauliCompiler {
    num_qubits: usize,
}

impl PauliCompiler {
    pub fn new(num_qubits: usize) -> Self {
        Self { num_qubits }
    }

    pub fn compile(&self, expr: &str) -> Result<SparseHerm, String> {
        let mut h = CsMat::zero((1 << self.num_qubits, 1 << self.num_qubits));

        for term in expr.split('+') {
            let term = term.trim();
            if term.is_empty() {
                continue;
            }
            let (coeff_str, pauli_str) = self.extract_coeff(term)?;
            let coeff: f64 = coeff_str.parse().map_err(|_| "Invalid coefficient")?;

            let pauli: Vec<PauliOp> = pauli_str
                .chars()
                .map(|c| match c {
                    'I' => PauliOp::I,
                    'X' => PauliOp::X,
                    'Y' => PauliOp::Y,
                    'Z' => PauliOp::Z,
                    _ => panic!("Invalid Pauli char: {}", c),
                })
                .collect();

            if pauli.len() != self.num_qubits {
                return Err(format!(
                    "Pauli term length mismatch: {} != {}",
                    pauli.len(),
                    self.num_qubits
                ));
            }

            let matrix = self.tensor_product(&pauli);
            for (i, row) in matrix.iter().enumerate() {
                for (j, &val) in row.iter().enumerate() {
                    if val.norm_sqr() > 1e-14 {
                        let final_val = val * coeff;
                        h.insert(i, j, final_val);
                    }
                }
            }
        }

        Ok(h)
    }

    fn extract_coeff<'a>(&self, term: &'a str) -> Result<(&'a str, &'a str), String> {
        let term = term.trim();
        if term.is_empty() {
            return Err("Empty term".into());
        }
        let mut split_at = 0;
        for (i, c) in term.chars().enumerate() {
            if c.is_alphabetic() {
                split_at = i;
                break;
            }
        }
        let coeff = &term[..split_at].trim_end();
        let pauli = &term[split_at..];
        Ok((if coeff.is_empty() { "1.0" } else { coeff }, pauli))
    }

    fn tensor_product(&self, ops: &[PauliOp]) -> Vec<Vec<Complex64>> {
        let mut result = vec![vec![Complex64::new(1.0, 0.0)]];
        for op in ops {
            let mat = op.to_matrix();
            let mut new = vec![vec![Complex64::zero(); result[0].len() * 2]; result.len() * 2];

            for i in 0..result.len() {
                for j in 0..result[0].len() {
                    let v = result[i][j];
                    new[i * 2 + 0][j * 2 + 0] = v * mat[0][0];
                    new[i * 2 + 0][j * 2 + 1] = v * mat[0][1];
                    new[i * 2 + 1][j * 2 + 0] = v * mat[1][0];
                    new[i * 2 + 1][j * 2 + 1] = v * mat[1][1];
                }
            }
            result = new;
        }
        result
    }
}
