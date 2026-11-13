//! Exact weighted-l1 projection distance by a dense rational simplex, its
//! primal-dual certificate, a certificate verifier, and the three-way
//! diagnostic classification.
//!
//! Ported from `code/python/src/po/dual_certifier.py` (omega_codex,
//! 2026-11-12). The LP formulation (`gamma = gamma+ - gamma-`, residual
//! `p - n`, column layout `[gamma+ | gamma- | p | n]`) is the one documented in
//! anomalon `omega_engine/crates_rs/omega_solvers/src/solver_lp_exact_simplex.rs`
//! (anomalon cdbd787a9f); that file uses a sparse revised simplex, while this
//! port keeps the Python dense tableau with Bland's rule so iteration counts
//! and the chosen optimal vertex match the Python. The verifier checks follow
//! the weak-duality reading of anomalon `omega_functional/src/phi1.rs`
//! (`verify_exact_certificate`): adapted, not copied.
//!
//! What the verifier establishes: for the supplied `d_k`, cochain `H` and
//! weights, the certificate's residual equals `H - d_k T`, its value equals
//! `||R||_{1,w}`, the dual `Y` satisfies `d_k^T Y = 0` and `|Y_i| <= w_i`, and
//! `<Y, H>` equals that value. By weak duality this makes the value the exact
//! minimum of `||H - d_k T||_{1,w}` over rational `T`. It is a statement about
//! this one finite LP and nothing more.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use super::core_types::{Outcome, RationalMatrix, RefusalCode, Refused};
use super::simplicial::all_zero;

/// Three-way classification of a solved obstruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiagnosticTrichotomy {
    /// Distance zero: the cochain is a coboundary.
    ExactClass,
    /// Distance positive and `d_{k+1} R = 0`.
    ClosedResidual,
    /// Distance positive and `d_{k+1} R != 0`.
    ActiveClosureFailure,
}

/// Primal-dual certificate. Fields are public so a verifier can be tested on
/// tampered copies; the `is_*` flags are what the solver observed and are not
/// trusted by [`verify_dual_witness_certificate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualWitnessCertificate {
    pub primal_value: BigRational,
    pub dual_value: BigRational,
    pub duality_gap: BigRational,
    pub is_zero_gap: bool,
    pub optimal_gauge_t: Vec<BigRational>,
    pub optimal_residual_r: Vec<BigRational>,
    pub dual_witness_y: Vec<BigRational>,
    pub weights: Vec<BigRational>,
    pub iterations: usize,
    pub is_cocycle_certified: bool,
    pub is_subgradient_certified: bool,
}

/// Raw output of [`solve_exact_l1_lp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1LpSolution {
    pub primal_value: BigRational,
    pub dual_value: BigRational,
    pub gamma: Vec<BigRational>,
    pub y: Vec<BigRational>,
    pub iterations: usize,
}

/// Default pivot cap, as in the Python.
pub const DEFAULT_MAX_ITER: usize = 10_000;

/// Solve `min_gamma ||b - M gamma||_{1,w}` by an exact dense tableau simplex
/// with Bland's rule.
///
/// Standard form: `min sum_i w_i (p_i + n_i)` subject to
/// `M gamma+ - M gamma- + p - n = b`, all variables non-negative. The start
/// basis is `p_i` (if `b_i >= 0`) or `n_i`, which is feasible. The dual is
/// read as `y_i = w_i - r_{p_i}` from the final reduced costs.
///
/// `weights = None` means all ones. Refuses non-positive weights, ragged or
/// mismatched `M`, an unbounded ratio test, or no convergence in `max_iter`
/// pivots (Python raised `ValueError`/`RuntimeError` in these cases).
pub fn solve_exact_l1_lp(
    m_rows: &[Vec<BigRational>],
    b: &[BigRational],
    weights: Option<&[BigRational]>,
    max_iter: usize,
) -> Outcome<L1LpSolution> {
    let m = b.len();
    if m_rows.len() != m {
        return Err(Refused::invalid(format!(
            "Matrix has {} rows but right-hand side has {m} entries",
            m_rows.len()
        )));
    }
    let k = m_rows.first().map_or(0, Vec::len);
    if m_rows.iter().any(|r| r.len() != k) {
        return Err(Refused::invalid("Ragged constraint matrix"));
    }
    let w: Vec<BigRational> = match weights {
        None => vec![BigRational::one(); m],
        Some(w) => {
            if w.len() != m {
                return Err(Refused::invalid(format!(
                    "Weights length {} does not match row dimension {m}",
                    w.len()
                )));
            }
            if w.iter().any(|wi| !wi.is_positive()) {
                return Err(Refused::invalid(
                    "All weights must be strictly positive rational numbers",
                ));
            }
            w.to_vec()
        }
    };

    if m == 0 {
        return Ok(L1LpSolution {
            primal_value: BigRational::zero(),
            dual_value: BigRational::zero(),
            gamma: vec![BigRational::zero(); k],
            y: Vec::new(),
            iterations: 0,
        });
    }
    if k == 0 {
        let primal: BigRational = (0..m).map(|i| &w[i] * b[i].abs()).sum();
        let y: Vec<BigRational> = (0..m)
            .map(|i| {
                if b[i].is_positive() {
                    w[i].clone()
                } else if b[i].is_negative() {
                    -w[i].clone()
                } else {
                    BigRational::zero()
                }
            })
            .collect();
        let dual: BigRational = (0..m).map(|i| &b[i] * &y[i]).sum();
        return Ok(L1LpSolution {
            primal_value: primal,
            dual_value: dual,
            gamma: Vec::new(),
            y,
            iterations: 0,
        });
    }

    let n_vars = 2 * k + 2 * m;
    let zero = BigRational::zero();
    let mut tab = vec![vec![zero.clone(); n_vars + 1]; m + 1];
    let mut basis = Vec::with_capacity(m);
    for i in 0..m {
        let (sigma, rhs) = if !b[i].is_negative() {
            basis.push(2 * k + i);
            (BigRational::one(), b[i].clone())
        } else {
            basis.push(2 * k + m + i);
            (-BigRational::one(), -b[i].clone())
        };
        let row = i + 1;
        tab[row][n_vars] = rhs;
        for j in 0..k {
            let val = &sigma * &m_rows[i][j];
            tab[row][k + j] = -val.clone();
            tab[row][j] = val;
        }
        tab[row][2 * k + i] = sigma.clone();
        tab[row][2 * k + m + i] = -sigma;
    }
    let cost = |j: usize| -> BigRational {
        if j < 2 * k {
            BigRational::zero()
        } else if j < 2 * k + m {
            w[j - 2 * k].clone()
        } else {
            w[j - 2 * k - m].clone()
        }
    };
    for j in 0..n_vars {
        let cb_dot_a: BigRational = (0..m).map(|i| &w[i] * &tab[i + 1][j]).sum();
        tab[0][j] = cost(j) - cb_dot_a;
    }

    let mut it = 0;
    let mut optimal = false;
    while it < max_iter {
        it += 1;
        let Some(entering) = (0..n_vars).find(|&j| tab[0][j].is_negative()) else {
            optimal = true;
            break;
        };
        let mut best: Option<BigRational> = None;
        let mut pivot_row = 0usize; // 0 = none
        for i in 0..m {
            let coeff = &tab[i + 1][entering];
            if coeff.is_positive() {
                let ratio = &tab[i + 1][n_vars] / coeff;
                match &best {
                    None => {
                        best = Some(ratio);
                        pivot_row = i + 1;
                    }
                    Some(b0) if ratio < *b0 => {
                        best = Some(ratio);
                        pivot_row = i + 1;
                    }
                    Some(b0) if ratio == *b0 && basis[i] < basis[pivot_row - 1] => {
                        pivot_row = i + 1;
                    }
                    _ => {}
                }
            }
        }
        if pivot_row == 0 {
            return Err(Refused::new(
                RefusalCode::NumericalRefusal,
                "Unbounded linear program encountered (incompatible with L1 geometry)",
            ));
        }
        let pv = tab[pivot_row][entering].clone();
        for v in tab[pivot_row].iter_mut() {
            *v = &*v / &pv;
        }
        let prow = tab[pivot_row].clone();
        for (r, row) in tab.iter_mut().enumerate() {
            if r != pivot_row && !row[entering].is_zero() {
                let factor = row[entering].clone();
                for (col, v) in row.iter_mut().enumerate() {
                    *v -= &factor * &prow[col];
                }
            }
        }
        basis[pivot_row - 1] = entering;
    }
    if !optimal {
        return Err(Refused::new(
            RefusalCode::NumericalRefusal,
            format!("Exact simplex did not converge within {max_iter} iterations"),
        ));
    }

    let mut x = vec![BigRational::zero(); n_vars];
    for i in 0..m {
        x[basis[i]] = tab[i + 1][n_vars].clone();
    }
    let gamma: Vec<BigRational> = (0..k).map(|j| &x[j] - &x[k + j]).collect();
    let primal: BigRational = (0..m)
        .map(|i| &w[i] * (&x[2 * k + i] + &x[2 * k + m + i]))
        .sum();
    let y: Vec<BigRational> = (0..m).map(|i| &w[i] - &tab[0][2 * k + i]).collect();
    let dual: BigRational = (0..m).map(|i| &b[i] * &y[i]).sum();
    Ok(L1LpSolution {
        primal_value: primal,
        dual_value: dual,
        gamma,
        y,
        iterations: it,
    })
}

/// `Phi_k([H]) = min_T ||H - d_k T||_{1,w}` with its primal-dual certificate.
///
/// Refuses `InvalidInput` on a row-count mismatch and `NumericalRefusal` when
/// the LP refuses (including bad weights, as in the Python, which caught every
/// solver exception under that code).
pub fn solve_projection_obstruction(
    d_k: &RationalMatrix,
    cochain: &[BigRational],
    weights: Option<&[BigRational]>,
) -> Outcome<DualWitnessCertificate> {
    if d_k.rows != cochain.len() {
        return Err(Refused::invalid(format!(
            "Dimension mismatch: d_k has {} rows, cochain has {} components",
            d_k.rows,
            cochain.len()
        )));
    }
    let w: Vec<BigRational> = match weights {
        Some(w) => w.to_vec(),
        None => vec![BigRational::one(); d_k.rows],
    };
    let numerical = |e: Refused| Refused::new(RefusalCode::NumericalRefusal, e.message);
    let sol = solve_exact_l1_lp(&d_k.data, cochain, Some(&w), DEFAULT_MAX_ITER).map_err(numerical)?;
    let gap = &sol.primal_value - &sol.dual_value;
    let dt = if d_k.cols > 0 {
        d_k.matvec(&sol.gamma).map_err(numerical)?
    } else {
        vec![BigRational::zero(); d_k.rows]
    };
    let residual: Vec<BigRational> = cochain.iter().zip(&dt).map(|(h, d)| h - d).collect();
    let is_cocycle = if d_k.cols > 0 {
        all_zero(&d_k.transpose().matvec(&sol.y).map_err(numerical)?)
    } else {
        true
    };
    let is_subgradient = sol.y.iter().zip(&w).all(|(y, wi)| y.abs() <= *wi);
    Ok(DualWitnessCertificate {
        is_zero_gap: gap.is_zero(),
        primal_value: sol.primal_value,
        dual_value: sol.dual_value,
        duality_gap: gap,
        optimal_gauge_t: sol.gamma,
        optimal_residual_r: residual,
        dual_witness_y: sol.y,
        weights: w,
        iterations: sol.iterations,
        is_cocycle_certified: is_cocycle,
        is_subgradient_certified: is_subgradient,
    })
}

fn mismatch(msg: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::CertificateMismatch, msg)
}

/// Recompute every claim of a certificate against `d_k` and `H`.
///
/// Checks, in order: dimensions; `R = H - d_k T`; `primal = ||R||_{1,w}`;
/// `dual = <Y, H>`; zero gap (`gap = 0`, `primal = dual`, flag set);
/// `d_k^T Y = 0`; `|Y_i| <= w_i`; and `Y_i R_i = w_i |R_i|`. Weights are taken
/// from the certificate and are not re-checked for positivity, as in the
/// Python. Every failure is `CertificateMismatch`.
pub fn verify_dual_witness_certificate(
    cert: &DualWitnessCertificate,
    d_k: &RationalMatrix,
    cochain: &[BigRational],
) -> Outcome<()> {
    let m = cochain.len();
    if cert.weights.len() != m || cert.optimal_residual_r.len() != m || cert.dual_witness_y.len() != m {
        return Err(mismatch("Certificate dimension mismatch with input cochain"));
    }
    let dt = if d_k.cols > 0 {
        d_k.matvec(&cert.optimal_gauge_t).map_err(|e| mismatch(e.message))?
    } else {
        vec![BigRational::zero(); m]
    };
    if dt.len() != m {
        return Err(mismatch("Certificate dimension mismatch with input cochain"));
    }
    let expected_r: Vec<BigRational> = cochain.iter().zip(&dt).map(|(h, d)| h - d).collect();
    if cert.optimal_residual_r != expected_r {
        return Err(mismatch("Residual vector does not match H - d_k T*"));
    }
    let computed_primal: BigRational = (0..m)
        .map(|i| &cert.weights[i] * cert.optimal_residual_r[i].abs())
        .sum();
    if cert.primal_value != computed_primal {
        return Err(mismatch(format!(
            "Primal value mismatch: certificate has {}, computed {computed_primal}",
            cert.primal_value
        )));
    }
    let computed_dual: BigRational = (0..m).map(|i| &cert.dual_witness_y[i] * &cochain[i]).sum();
    if cert.dual_value != computed_dual {
        return Err(mismatch(format!(
            "Dual value mismatch: certificate has {}, computed {computed_dual}",
            cert.dual_value
        )));
    }
    if !cert.duality_gap.is_zero() || cert.primal_value != cert.dual_value || !cert.is_zero_gap {
        return Err(mismatch(format!("Non-zero duality gap: {}", cert.duality_gap)));
    }
    if d_k.cols > 0 {
        let adj = d_k
            .transpose()
            .matvec(&cert.dual_witness_y)
            .map_err(|e| mismatch(e.message))?;
        if !all_zero(&adj) {
            return Err(mismatch(
                "Dual variable violates cocycle orthogonality condition d_k^* Y* == 0",
            ));
        }
    }
    for i in 0..m {
        if cert.dual_witness_y[i].abs() > cert.weights[i] {
            return Err(mismatch(format!(
                "Dual variable exceeds weight bound at index {i}: |{}| > {}",
                cert.dual_witness_y[i], cert.weights[i]
            )));
        }
    }
    for i in 0..m {
        let lhs = &cert.dual_witness_y[i] * &cert.optimal_residual_r[i];
        let rhs = &cert.weights[i] * cert.optimal_residual_r[i].abs();
        if lhs != rhs {
            return Err(mismatch(format!("Complementary slackness violated at index {i}")));
        }
    }
    Ok(())
}

/// Classify a solved certificate.
///
/// `d_next` is the next coboundary `d_{k+1}` and is required: a complex with
/// no `(k+2)`-cells passes its `0 x m` coboundary, and closure then holds
/// vacuously. The Python accepted `None` and returned `CLOSED_RESIDUAL`
/// without checking anything; the port does not offer that path. Refuses when
/// `d_next` does not act on vectors of the residual's length.
pub fn classify_diagnostic_trichotomy(
    cert: &DualWitnessCertificate,
    d_next: &RationalMatrix,
) -> Outcome<DiagnosticTrichotomy> {
    if cert.primal_value.is_zero() {
        return Ok(DiagnosticTrichotomy::ExactClass);
    }
    let dr = d_next.matvec(&cert.optimal_residual_r)?;
    if all_zero(&dr) {
        Ok(DiagnosticTrichotomy::ClosedResidual)
    } else {
        Ok(DiagnosticTrichotomy::ActiveClosureFailure)
    }
}
