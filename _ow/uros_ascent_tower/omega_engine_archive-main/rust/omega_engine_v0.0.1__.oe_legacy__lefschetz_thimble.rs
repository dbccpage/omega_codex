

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
