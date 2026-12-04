//! Finite computation: a finite Fisher form on a closed ring of points, three ways to write
//! it. Port of `scripts/check_discrete_fisher.py`.
//!
//! What is computed (exact rationals throughout, no floating point).
//! A ring is a table a_0 .. a_{N-1} of positive integers read cyclically; rho_k = a_k^2.
//!     G(a)      = sum_k (a_{k+1} - a_k)^2
//!     F_mid     = sum_k (rho_{k+1} - rho_k)^2 / ((a_k + a_{k+1}) / 2)^2
//!     F_forward = sum_k (rho_{k+1} - rho_k)^2 / rho_k
//!     F_mean    = sum_k (rho_{k+1} - rho_k)^2 / ((rho_k + rho_{k+1}) / 2)
//!     Lap(a)_j  = a_{j+1} + a_{j-1} - 2 a_j
//!  1. Ring step. For every ring with N = 3..6 and entries in 1..3, every j and every move e in
//!     [`moves`]: G(a + e at j) - G(a) = -2 e Lap(a)_j + 2 e^2. This is the ring form of
//!     energy_bump in fm/lean/Math/WitnessedDifference/DiscreteFisher.lean, which is stated for a
//!     chain.
//!  2. Three forms. On every such ring: F_mid = 4 G; F_forward - 4 G =
//!     sum (b - a)^3 (b + 3a) / a^2 over neighbouring pairs (a, b); F_mean - 4 G =
//!     -2 sum (b - a)^4 / (a^2 + b^2). Counted: rings where the forward remainder is positive,
//!     negative, zero; rings where the mean remainder is positive (must be none).
//!  3. Flat rings. The rings where Lap(a)_j = 0 for every j are counted and compared with the
//!     constant rings.
//!  4. Exact first-order change in rho. Each form is a rational function of the entries of rho
//!     (F_mid through a = sqrt rho, taken on the table a). Its partial derivative in rho_j is
//!     computed exactly by carrying (value, first-order coefficient) pairs ([`Jet`]) through
//!     +, -, *, /. Checked: d(4 G)/d rho_j = -4 Lap(a)_j / a_j on every ring. Reported: on how
//!     many (ring, j) the forward and mean forms give the same number, and whether they do on
//!     constant rings.
//!  5. One family. Rings a_k = M + s_k with s = (0, 1, 0, -1) and M = 10, 100, 1000: the
//!     difference between the forward form's first-order coefficient and -4 Lap(a)_j / a_j,
//!     divided by the latter, at j = 1, as an exact fraction for each M. Reported, and checked
//!     to shrink in absolute value along these three values. No limit is claimed.
//!  6. Cross-multiplied, as exact integers, at every site of every ring (the finite
//!     counterpart of `density_coeff_cross`, added with PR 76). With top = d(4 G)/d a_j and
//!     bottom = d(rho_j)/d a_j, both integers ([`coefficients_in_a`]): top = -8 Lap(a)_j,
//!     bottom = 2 a_j, slope * bottom = top, and slope * a_j = -4 Lap(a)_j, where slope is
//!     the first-order change of the first form (4 G, equal to F_mid) per unit of rho_j.
//!     Factor of four: the Lean coefficient `d` of `density_coeff_cross` is for G itself (one
//!     pair sum, `amp_step`), so slope = 4 d. Counted: sites where the slope is not an
//!     integer, so the quotient is a fraction there.
//!
//! Task, comparison class, cost measure of the one minimum (statement 3 with step 1). Task:
//! choose the entry a_j given its two neighbours. Comparison class: all rational moves e of
//! that one entry. Cost measure: G. By step 1 the cost changes by -2 e Lap(a)_j + 2 e^2, so
//! the entry is the least-cost choice exactly when Lap(a)_j = 0.
//!
//! Negative cases, each must be refused: "the forward form equals 4 G on every ring"; "the
//! forward remainder has one sign"; "some ring that is not constant has Lap(a)_j = 0 for all
//! j"; "the mean form exceeds 4 G on some ring"; "the ring step has a remainder beyond 2 e^2";
//! "the density coefficient is an integer at every site".
//!
//! Source: new code for the slice "discrete Fisher form" of the study "Three action
//! principles, one witness?" (2026-11-12). Nothing is copied from a legacy repository. The
//! form follows L. Smolin, arXiv:1506.02938 v1, eq. (31), as recorded in
//! docs/wdp_discrete_fisher.md.
//!
//! Bound: N = 3..6, entries 1..3, the five moves; three rings of 4 points in step 5. A pass
//! shows only the counts printed, at these bounds.

use crate::pyjson::{obj, Style, J};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::ops::{Add, Div, Mul, Sub};

pub type Q = BigRational;

pub fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

/// The moves of the ring-step check: 1, -1, 2, 1/2, -3/2.
pub fn moves() -> Vec<Q> {
    vec![q(1, 1), q(-1, 1), q(2, 1), q(1, 2), q(-3, 2)]
}
pub const SIZES: [usize; 4] = [3, 4, 5, 6];
pub const ENTRIES: [i64; 3] = [1, 2, 3];

/// What the forms need of a number: the four operations and the integers.
pub trait Num: Clone + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self> {
    fn int(n: i64) -> Self;
}

impl Num for Q {
    fn int(n: i64) -> Q {
        q(n, 1)
    }
}

/// A value with its first-order coefficient in one chosen variable; exact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Jet {
    pub value: Q,
    pub slope: Q,
}

impl Jet {
    pub fn new(value: Q, slope: i64) -> Jet {
        Jet { value, slope: q(slope, 1) }
    }
}

impl Num for Jet {
    fn int(n: i64) -> Jet {
        Jet::new(q(n, 1), 0)
    }
}
impl Add for Jet {
    type Output = Jet;
    fn add(self, o: Jet) -> Jet {
        Jet { value: self.value + o.value, slope: self.slope + o.slope }
    }
}
impl Sub for Jet {
    type Output = Jet;
    fn sub(self, o: Jet) -> Jet {
        Jet { value: self.value - o.value, slope: self.slope - o.slope }
    }
}
impl Mul for Jet {
    type Output = Jet;
    fn mul(self, o: Jet) -> Jet {
        Jet { slope: self.slope * &o.value + &self.value * o.slope, value: self.value * o.value }
    }
}
impl Div for Jet {
    type Output = Jet;
    fn div(self, o: Jet) -> Jet {
        Jet { slope: (self.slope * &o.value - &self.value * o.slope) / (&o.value * &o.value), value: self.value / o.value }
    }
}

pub fn lap(a: &[Q], j: usize) -> Q {
    let n = a.len();
    &a[(j + 1) % n] + &a[(j + n - 1) % n] - q(2, 1) * &a[j]
}

pub fn energy<T: Num>(a: &[T]) -> T {
    let n = a.len();
    (0..n).fold(T::int(0), |total, k| {
        let d = a[(k + 1) % n].clone() - a[k].clone();
        total + d.clone() * d
    })
}

pub fn form_forward<T: Num>(rho: &[T]) -> T {
    let n = rho.len();
    (0..n).fold(T::int(0), |total, k| {
        let d = rho[(k + 1) % n].clone() - rho[k].clone();
        total + d.clone() * d / rho[k].clone()
    })
}

pub fn form_mean<T: Num>(rho: &[T]) -> T {
    let n = rho.len();
    (0..n).fold(T::int(0), |total, k| {
        let d = rho[(k + 1) % n].clone() - rho[k].clone();
        total + T::int(2) * (d.clone() * d) / (rho[k].clone() + rho[(k + 1) % n].clone())
    })
}

pub fn form_mid<T: Num>(a: &[T]) -> T {
    let n = a.len();
    (0..n).fold(T::int(0), |total, k| {
        let (x, y) = (a[k].clone(), a[(k + 1) % n].clone());
        let d = y.clone() * y.clone() - x.clone() * x.clone();
        total + T::int(4) * (d.clone() * d) / ((x.clone() + y.clone()) * (x + y))
    })
}

fn jets(values: &[Q], j: usize) -> Vec<Jet> {
    values.iter().enumerate().map(|(k, v)| Jet::new(v.clone(), i64::from(k == j))).collect()
}

/// Exact partial derivative of a form of rho in rho_j.
pub fn slope_in_rho(form: fn(&[Jet]) -> Jet, rho: &[Q], j: usize) -> Q {
    form(&jets(rho, j)).slope
}

/// Exact partial derivative of 4 G(a) in rho_j = a_j^2: the slope in a_j divided by the slope
/// of rho_j in a_j, both computed by [`Jet`].
pub fn slope_of_energy_in_rho(a: &[Q], j: usize) -> Q {
    let (top, bottom) = coefficients_in_a(a, j);
    top / bottom
}

/// The two first-order coefficients in a_j: of 4 G (top) and of rho_j = a_j^2 (bottom). On an
/// integer table both are integers: 4 times the coefficient of `amp_step`, and that of
/// `rho_step`.
pub fn coefficients_in_a(a: &[Q], j: usize) -> (Q, Q) {
    let js = jets(a, j);
    let top = (Jet::int(4) * energy(&js)).slope;
    let bottom = (js[j].clone() * js[j].clone()).slope;
    (top, bottom)
}

fn pow(x: &Q, n: usize) -> Q {
    (0..n).fold(q(1, 1), |p, _| p * x)
}

/// Every table of length `n` over [`ENTRIES`], in lexicographic order.
fn tables(n: usize) -> Vec<Vec<i64>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        out = out.into_iter().flat_map(|t| ENTRIES.iter().map(move |e| [t.clone(), vec![*e]].concat())).collect();
    }
    out
}

/// The report object; `verdict` is PASS or FAIL.
pub fn run() -> J {
    let (mut step_cases, mut step_failures, mut rings) = (0u64, 0u64, 0u64);
    let (mut mid_failures, mut split_failures) = (0u64, 0u64);
    let (mut fwd_pos, mut fwd_neg, mut fwd_zero, mut mean_positive) = (0u64, 0u64, 0u64, 0u64);
    let (mut flat, mut constant, mut flat_not_constant) = (0u64, 0u64, 0u64);
    let (mut slope_cases, mut slope_failures, mut forward_same, mut mean_same) = (0u64, 0u64, 0u64, 0u64);
    let (mut fwd_differs_const, mut mean_differs_const) = (0u64, 0u64);
    let (mut cross_cases, mut cross_failures, mut slope_not_integer) = (0u64, 0u64, 0u64);
    let (two, four) = (q(2, 1), q(4, 1));
    let moves = moves();
    for n in SIZES {
        for table in tables(n) {
            let a: Vec<Q> = table.iter().map(|x| q(*x, 1)).collect();
            let rho: Vec<Q> = a.iter().map(|x| x * x).collect();
            rings += 1;
            let g = energy(&a);
            for j in 0..n {
                for e in &moves {
                    let mut moved = a.clone();
                    moved[j] = &moved[j] + e;
                    step_cases += 1;
                    if energy(&moved) - &g != -&two * e * lap(&a, j) + &two * e * e {
                        step_failures += 1;
                    }
                }
            }
            let pairs: Vec<(&Q, &Q)> = (0..n).map(|k| (&a[k], &a[(k + 1) % n])).collect();
            let (f_fwd, f_mean) = (form_forward(&rho), form_mean(&rho));
            if form_mid(&a) != &four * &g {
                mid_failures += 1;
            }
            let rem_fwd: Q = pairs.iter().map(|(x, y)| pow(&(*y - *x), 3) * (*y + q(3, 1) * *x) / (*x * *x)).sum();
            let rem_mean: Q = -&two * pairs.iter().map(|(x, y)| pow(&(*y - *x), 4) / (*x * *x + *y * *y)).sum::<Q>();
            if f_fwd - &four * &g != rem_fwd || f_mean - &four * &g != rem_mean {
                split_failures += 1;
            }
            if rem_fwd.is_positive() {
                fwd_pos += 1;
            } else if rem_fwd.is_negative() {
                fwd_neg += 1;
            } else {
                fwd_zero += 1;
            }
            mean_positive += u64::from(rem_mean.is_positive());
            let is_flat = (0..n).all(|j| lap(&a, j).is_zero());
            let is_constant = table.iter().all(|x| *x == table[0]);
            flat += u64::from(is_flat);
            constant += u64::from(is_constant);
            flat_not_constant += u64::from(is_flat && !is_constant);
            for j in 0..n {
                let l = lap(&a, j);
                let target = -&four * &l / &a[j];
                slope_cases += 1;
                let slope = slope_of_energy_in_rho(&a, j);
                if slope != target {
                    slope_failures += 1;
                }
                // Step 6: every comparison below is between integers.
                cross_cases += 1;
                let (top, bottom) = coefficients_in_a(&a, j);
                let product = &slope * &a[j];
                let cross_ok = top.is_integer()
                    && bottom.is_integer()
                    && top == q(-8, 1) * &l
                    && bottom == &two * &a[j]
                    && &slope * &bottom == top
                    && product.is_integer()
                    && product == -&four * &l;
                cross_failures += u64::from(!cross_ok);
                slope_not_integer += u64::from(!slope.is_integer());
                let same_fwd = slope_in_rho(form_forward::<Jet>, &rho, j) == target;
                let same_mean = slope_in_rho(form_mean::<Jet>, &rho, j) == target;
                forward_same += u64::from(same_fwd);
                mean_same += u64::from(same_mean);
                if is_constant {
                    fwd_differs_const += u64::from(!same_fwd);
                    mean_differs_const += u64::from(!same_mean);
                }
            }
        }
    }

    let mut family = Vec::new();
    let mut previous: Option<Q> = None;
    let mut shrinking = true;
    for m in [10i64, 100, 1000] {
        let a: Vec<Q> = [0, 1, 0, -1].iter().map(|s| q(m + s, 1)).collect();
        let rho: Vec<Q> = a.iter().map(|x| x * x).collect();
        let target = -&four * lap(&a, 1) / &a[1];
        let ratio = (slope_in_rho(form_forward::<Jet>, &rho, 1) - &target) / &target;
        family.push((m.to_string(), J::from(ratio.to_string())));
        if let Some(p) = &previous {
            if ratio.abs() >= p.abs() {
                shrinking = false;
            }
        }
        previous = Some(ratio);
    }

    let refused = |b: bool| J::from(if b { "REFUSED" } else { "NOT REFUSED" });
    let negatives = [
        ("forward_equals_4G_on_every_ring", fwd_pos + fwd_neg > 0),
        ("forward_remainder_has_one_sign", fwd_pos > 0 && fwd_neg > 0),
        ("a_ring_that_is_not_constant_is_flat", flat_not_constant == 0),
        ("mean_form_exceeds_4G", mean_positive == 0),
        ("ring_step_has_a_further_remainder", step_failures == 0),
        ("density_coefficient_is_an_integer_at_every_site", slope_not_integer > 0),
    ];
    let ok = step_failures == 0
        && mid_failures == 0
        && split_failures == 0
        && slope_failures == 0
        && fwd_differs_const == 0
        && mean_differs_const == 0
        && cross_failures == 0
        && shrinking
        && flat == constant
        && negatives.iter().all(|(_, r)| *r);
    obj(vec![
        ("work_units", J::from(rings)),
        ("rings", J::from(rings)),
        ("ring_step_cases", J::from(step_cases)),
        ("ring_step_failures", J::from(step_failures)),
        ("mid_form_differs_from_4G", J::from(mid_failures)),
        ("remainder_formula_failures", J::from(split_failures)),
        ("forward_remainder_sign_counts", obj(vec![("positive", J::from(fwd_pos)), ("negative", J::from(fwd_neg)), ("zero", J::from(fwd_zero))])),
        ("mean_remainder_positive", J::from(mean_positive)),
        ("flat_rings", J::from(flat)),
        ("constant_rings", J::from(constant)),
        ("flat_rings_not_constant", J::from(flat_not_constant)),
        ("slope_cases", J::from(slope_cases)),
        ("energy_slope_failures", J::from(slope_failures)),
        ("forward_slope_equals_target", J::from(forward_same)),
        ("mean_slope_equals_target", J::from(mean_same)),
        ("forward_slope_differs_on_constant_rings", J::from(fwd_differs_const)),
        ("mean_slope_differs_on_constant_rings", J::from(mean_differs_const)),
        ("cross_multiplied_cases", J::from(cross_cases)),
        ("cross_multiplied_failures", J::from(cross_failures)),
        ("density_coefficient_not_integer", J::from(slope_not_integer)),
        ("family_relative_difference_at_j1", J::Obj(family)),
        ("family_shrinks_over_the_three_values", J::from(shrinking)),
        ("negative_cases", J::Obj(negatives.iter().map(|(k, r)| (k.to_string(), refused(*r))).collect())),
        ("verdict", J::from(if ok { "PASS" } else { "FAIL" })),
    ])
}

/// `check_discrete_fisher [--report PATH]`: prints the report (indent 2, sorted keys) and
/// writes it to PATH when given. Exit codes: 0 PASS, 1 FAIL or the report cannot be written,
/// 2 usage error.
pub fn main(args: &[String]) -> i32 {
    let report_path = match args {
        [] => None,
        [flag, path] if flag == "--report" => Some(path.clone()),
        [flag] if flag.starts_with("--report=") => Some(flag["--report=".len()..].to_string()),
        _ => {
            eprintln!("usage: check_discrete_fisher [--report REPORT]");
            return 2;
        }
    };
    let report = run();
    let text = report.dumps(Style::SORTED_INDENT2);
    if let Some(path) = report_path {
        if let Err(e) = std::fs::write(&path, format!("{text}\n")) {
            eprintln!("check_discrete_fisher: {path}: {e}");
            return 1;
        }
    }
    println!("{text}");
    i32::from(report.get("verdict") != Some(&J::from("PASS")))
}
