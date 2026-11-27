//! Chapter 19: the Sorkin three-path sum under |.|^p readout, square roots in Q(i),
//! the PR box against a nonnegative global table (exact LP), and two instruments with
//! one POVM.
//!
//! Port of `ch19_unpaid_interfaces.py` (reconstructed from the Python), with changes:
//! - `pythagorean_phase_no_square_root` was hard-wired to norm-1 inputs; this port's
//!   [`gaussian_rational_sqrt`] finds a square root in Q(i) of any Gaussian rational or
//!   reports none, and the result is checked by squaring.
//! - `povm_does_not_determine_instrument` compared two literal post-states and never
//!   used the POVM. This port builds the Lueders instrument X -> E_k X E_k and a
//!   measure-and-prepare instrument X -> tr(E_k X) sigma_k with sigma_0 = |psi><psi|,
//!   psi = (3/5, 4/5), sigma_1 = |1><1|, recovers each instrument's effects as
//!   E[i][j] = tr(I_k(|j><i|)), and compares effects and the post-states on |0><0|.
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{mismatch, rat, rint, GaussianRational, Matrix, Outcome, Rat, Value};
use crate::wdp::linalg::matmul;
use crate::wdp::obstruction::{solve_standard_lp, DEFAULT_MAX_PIVOTS};

/// I_3 = P(ABC) - P(AB) - P(AC) - P(BC) + P(A) + P(B) + P(C), with P(S) = |sum S|^p.
pub fn sorkin_3path_alternating_sum(amplitudes: &[Rat; 3], power: u32) -> Rat {
    let p = |terms: &[&Rat]| {
        let s = terms.iter().fold(Rat::zero(), |a, t| a + *t).abs();
        (0..power).fold(Rat::one(), |acc, _| acc * &s)
    };
    let [a, b, c] = amplitudes;
    p(&[a, b, c]) - p(&[a, b]) - p(&[a, c]) - p(&[b, c]) + p(&[a]) + p(&[b]) + p(&[c])
}

fn int_sqrt(n: &BigInt) -> Option<BigInt> {
    if n.is_negative() {
        return None;
    }
    let r = n.sqrt();
    (&r * &r == *n).then_some(r)
}

/// The nonnegative rational square root of q, if q is a rational square.
pub fn rational_sqrt(q: &Rat) -> Option<Rat> {
    Some(Rat::new(int_sqrt(q.numer())?, int_sqrt(q.denom())?))
}

/// Whether q has a rational square root.
pub fn has_rational_square_root(q: &Rat) -> bool {
    rational_sqrt(q).is_some()
}

/// A square root of z = a + bi in Q(i), or None. With r = |z| (which must be
/// rational), a root u + vi has u^2 = (r + a)/2 and v^2 = (r - a)/2, sign(uv) = sign(b).
pub fn gaussian_rational_sqrt(z: &GaussianRational) -> Option<GaussianRational> {
    let r = rational_sqrt(&z.norm_sq())?;
    let two = rint(2);
    let u = rational_sqrt(&((&r + &z.re) / &two))?;
    let mut v = rational_sqrt(&((&r - &z.re) / &two))?;
    if z.im.is_negative() {
        v = -v;
    }
    let root = GaussianRational::new(u, v);
    (&(&root * &root) == z).then_some(root)
}

/// Whether (3 + 4i)/5 has no square root in Q(i).
pub fn pythagorean_phase_no_square_root() -> bool {
    gaussian_rational_sqrt(&GaussianRational::new(rat(3, 5), rat(4, 5))).is_none()
}

/// Result of [`pr_box_missing_global_section`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrBoxReport {
    pub chsh_value: Rat,
    pub classical_bound: Rat,
    pub violates_classical_bound: bool,
    pub has_nonnegative_global_table: bool,
    pub contextuality_witnessed: bool,
}

/// Feasibility LP for a nonnegative distribution over the 16 deterministic profiles
/// (a0, a1, b0, b1) reproducing p(a, b | x, y).
pub fn has_global_table(p: impl Fn(usize, usize, usize, usize) -> Rat) -> bool {
    let profiles: Vec<[usize; 4]> = (0..16).map(|m| [m >> 3 & 1, m >> 2 & 1, m >> 1 & 1, m & 1]).collect();
    let n = profiles.len();
    let mut rows: Matrix = vec![vec![Rat::one(); n]];
    let mut rhs = vec![Rat::one()];
    for x in 0..2 {
        for y in 0..2 {
            for a in 0..2 {
                for b in 0..2 {
                    rows.push(
                        profiles
                            .iter()
                            .map(|pr| {
                                if pr[x] == a && pr[2 + y] == b {
                                    Rat::one()
                                } else {
                                    Rat::zero()
                                }
                            })
                            .collect(),
                    );
                    rhs.push(p(x, y, a, b));
                }
            }
        }
    }
    solve_standard_lp(&vec![Rat::zero(); n], &rows, &rhs, DEFAULT_MAX_PIVOTS).is_ok()
}

/// PR box p(a, b | x, y) = 1/2 if a XOR b = x AND y: CHSH value 4 > 2, and the
/// global-table LP is infeasible.
pub fn pr_box_missing_global_section() -> PrBoxReport {
    let pr = |x: usize, y: usize, a: usize, b: usize| {
        if (a ^ b) == (x & y) {
            rat(1, 2)
        } else {
            Rat::zero()
        }
    };
    let e = |x, y| {
        let mut s = Rat::zero();
        for a in 0..2 {
            for b in 0..2 {
                let v = pr(x, y, a, b);
                s = if (a + b) % 2 == 0 { s + v } else { s - v };
            }
        }
        s
    };
    let chsh = e(0, 0) + e(0, 1) + e(1, 0) - e(1, 1);
    let bound = rint(2);
    let violates = chsh > bound;
    let table = has_global_table(pr);
    PrBoxReport {
        chsh_value: chsh,
        classical_bound: bound,
        violates_classical_bound: violates,
        has_nonnegative_global_table: table,
        contextuality_witnessed: violates && !table,
    }
}

/// Result of [`povm_does_not_determine_instrument`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PovmInstrumentReport {
    pub same_effects: bool,
    pub lueders_post_state: Matrix,
    pub prepare_post_state: Matrix,
    pub post_states_differ: bool,
    pub povm_underdetermines_instrument: bool,
}

fn trace(m: &Matrix) -> Rat {
    (0..m.len()).fold(Rat::zero(), |a, i| a + &m[i][i])
}

fn unit(i: usize, j: usize) -> Matrix {
    let mut m = vec![vec![Rat::zero(); 2]; 2];
    m[i][j] = Rat::one();
    m
}

fn effects_of(inst: &dyn Fn(usize, &Matrix) -> Matrix) -> Vec<Matrix> {
    (0..2)
        .map(|k| {
            (0..2)
                .map(|i| (0..2).map(|j| trace(&inst(k, &unit(j, i)))).collect())
                .collect()
        })
        .collect()
}

/// Two instruments with the computational-basis POVM: same effects, different
/// post-measurement states on |0><0|.
pub fn povm_does_not_determine_instrument() -> PovmInstrumentReport {
    let e = [unit(0, 0), unit(1, 1)];
    let psi = [rat(3, 5), rat(4, 5)];
    let sigma = [
        vec![
            vec![&psi[0] * &psi[0], &psi[0] * &psi[1]],
            vec![&psi[1] * &psi[0], &psi[1] * &psi[1]],
        ],
        unit(1, 1),
    ];
    let lueders = |k: usize, x: &Matrix| matmul(&matmul(&e[k], x), &e[k]);
    let prepare = |k: usize, x: &Matrix| {
        let t = trace(&matmul(&e[k], x));
        sigma[k]
            .iter()
            .map(|r| r.iter().map(|v| v * &t).collect())
            .collect::<Matrix>()
    };
    let same = effects_of(&lueders) == effects_of(&prepare);
    let rho0 = unit(0, 0);
    let l_post = lueders(0, &rho0);
    let p_post = prepare(0, &rho0);
    let differ = l_post != p_post;
    PovmInstrumentReport {
        same_effects: same,
        lueders_post_state: l_post,
        prepare_post_state: p_post,
        post_states_differ: differ,
        povm_underdetermines_instrument: same && differ,
    }
}

/// Sorkin at (1, 1, 1): 0 for p = 2, 36 for p = 4; the PR box; the instruments.
pub fn evaluate_ch19() -> Outcome<ChapterReport> {
    let amps = [rint(1), rint(1), rint(1)];
    let q = sorkin_3path_alternating_sum(&amps, 2);
    if !q.is_zero() {
        return Err(mismatch(format!("Quadratic Sorkin sum non-zero: got {q}")));
    }
    let q4 = sorkin_3path_alternating_sum(&amps, 4);
    if q4 != rint(36) {
        return Err(mismatch(format!("Quartic Sorkin sum mismatch: got {q4}")));
    }
    let pr = pr_box_missing_global_section();
    if !pr.violates_classical_bound || pr.has_nonnegative_global_table {
        return Err(mismatch("PR box contextuality demonstration failed"));
    }
    let povm = povm_does_not_determine_instrument();
    if !povm.povm_underdetermines_instrument {
        return Err(mismatch("POVM instrument underdetermination failed"));
    }
    Ok(report([
        ("chapter", Value::from(19i64)),
        ("sorkin_i3_quadratic_zero", Value::from(true)),
        ("sorkin_i3_quartic_nonzero", Value::from(q4)),
        ("pr_box_chsh_value", Value::from(pr.chsh_value)),
        ("pythagorean_no_sqrt_in_qi", Value::from(pythagorean_phase_no_square_root())),
        ("povm_underdetermines_instrument", Value::from(true)),
    ]))
}
