//! Finite computation: a finite Fisher form on a closed ring of points, three ways to write it,
//! and the density coefficient cross-multiplied.
//!
//! Rust version of `scripts/check_discrete_fisher.py` (same bounds, same report keys), with one
//! addition, step 6 below. Exact rationals throughout (`num-rational` over `num-bigint`), no
//! floating point.
//!
//! A ring is a table a_0 .. a_{N-1} of positive integers read cyclically; rho_k = a_k^2.
//!     G(a)      = sum_k (a_{k+1} - a_k)^2
//!     F_mid     = sum_k (rho_{k+1} - rho_k)^2 / ((a_k + a_{k+1}) / 2)^2
//!     F_forward = sum_k (rho_{k+1} - rho_k)^2 / rho_k
//!     F_mean    = sum_k (rho_{k+1} - rho_k)^2 / ((rho_k + rho_{k+1}) / 2)
//!     Lap(a)_j  = a_{j+1} + a_{j-1} - 2 a_j
//!  1. Ring step. For every ring with N = 3..6 and entries in 1..3, every j and every move e in
//!     MOVES: G(a + e at j) - G(a) = -2 e Lap(a)_j + 2 e^2 (ring form of `energy_bump`).
//!  2. Three forms. F_mid = 4 G; F_forward - 4 G = sum (b - a)^3 (b + 3a) / a^2;
//!     F_mean - 4 G = -2 sum (b - a)^4 / (a^2 + b^2). Sign counts of the two remainders.
//!  3. Flat rings: rings with Lap(a)_j = 0 at every j, compared with the constant rings.
//!  4. Exact first-order change in rho_j, by carrying (value, slope) pairs. Checked:
//!     d(4 G)/d rho_j = -4 Lap(a)_j / a_j. Reported: at how many sites the forward and mean
//!     forms give the same number.
//!  5. One family a = (M, M+1, M, M-1), M = 10, 100, 1000: relative difference of the forward
//!     form's slope from -4 Lap(a)_1 / a_1. Checked to shrink over the three values; no limit.
//!  6. Cross-multiplied, as exact integers, at every site of every ring. With
//!     top = d(4 G)/d a_j and bottom = d(rho_j)/d a_j, both integers (the coefficients of
//!     `amp_step` times 4 and of `rho_step` in `lean4/WitnessedDifference/DiscreteFisher.lean`):
//!     top = -8 Lap(a)_j, bottom = 2 a_j, and slope * a_j = -4 Lap(a)_j where slope is the
//!     first-order change of the first form (4 G, equal to F_mid) per unit of rho_j. This is
//!     the finite counterpart of `density_coeff_cross`. Also counted: sites where the slope
//!     is not an integer, so the quotient is a fraction there.
//!
//! Negative cases, each must be refused: "the forward form equals 4 G on every ring"; "the
//! forward remainder has one sign"; "some ring that is not constant is flat"; "the mean form
//! exceeds 4 G on some ring"; "the ring step has a remainder beyond 2 e^2"; "the density
//! coefficient is an integer at every site".
//!
//! Bound: N = 3..6, entries 1..3, moves e in MOVES; three rings of 4 points in step 5.
//! A pass shows only the counts printed, at these bounds.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde_json::{json, Map, Value};
use std::ops::{Add, Div, Mul, Sub};

pub type Q = BigRational;

pub fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

pub fn frac(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

pub fn moves() -> Vec<Q> {
    vec![q(1), q(-1), q(2), frac(1, 2), frac(-3, 2)]
}
pub const SIZES: [usize; 4] = [3, 4, 5, 6];
pub const ENTRIES: [i64; 3] = [1, 2, 3];

/// A value with its first-order coefficient in one chosen variable; exact.
#[derive(Clone, Debug, PartialEq)]
pub struct Jet {
    pub value: Q,
    pub slope: Q,
}

impl Jet {
    pub fn constant(value: Q) -> Jet {
        Jet { value, slope: Q::zero() }
    }
    pub fn scale(&self, k: i64) -> Jet {
        Jet { value: &self.value * q(k), slope: &self.slope * q(k) }
    }
}

impl Add for &Jet {
    type Output = Jet;
    fn add(self, o: &Jet) -> Jet {
        Jet { value: &self.value + &o.value, slope: &self.slope + &o.slope }
    }
}
impl Sub for &Jet {
    type Output = Jet;
    fn sub(self, o: &Jet) -> Jet {
        Jet { value: &self.value - &o.value, slope: &self.slope - &o.slope }
    }
}
impl Mul for &Jet {
    type Output = Jet;
    fn mul(self, o: &Jet) -> Jet {
        Jet {
            value: &self.value * &o.value,
            slope: &self.slope * &o.value + &self.value * &o.slope,
        }
    }
}
impl Div for &Jet {
    type Output = Jet;
    fn div(self, o: &Jet) -> Jet {
        Jet {
            value: &self.value / &o.value,
            slope: (&self.slope * &o.value - &self.value * &o.slope) / (&o.value * &o.value),
        }
    }
}

pub fn lap(a: &[Q], j: usize) -> Q {
    let n = a.len();
    &a[(j + 1) % n] + &a[(j + n - 1) % n] - &a[j] * q(2)
}

pub fn energy(a: &[Q]) -> Q {
    let n = a.len();
    (0..n).fold(Q::zero(), |t, k| {
        let d = &a[(k + 1) % n] - &a[k];
        t + &d * &d
    })
}

pub fn energy_jet(a: &[Jet]) -> Jet {
    let n = a.len();
    (0..n).fold(Jet::constant(Q::zero()), |t, k| {
        let d = &a[(k + 1) % n] - &a[k];
        &t + &(&d * &d)
    })
}

pub fn form_forward(rho: &[Jet]) -> Jet {
    let n = rho.len();
    (0..n).fold(Jet::constant(Q::zero()), |t, k| {
        let d = &rho[(k + 1) % n] - &rho[k];
        &t + &(&(&d * &d) / &rho[k])
    })
}

pub fn form_mean(rho: &[Jet]) -> Jet {
    let n = rho.len();
    (0..n).fold(Jet::constant(Q::zero()), |t, k| {
        let d = &rho[(k + 1) % n] - &rho[k];
        &t + &(&(&d * &d).scale(2) / &(&rho[k] + &rho[(k + 1) % n]))
    })
}

pub fn form_mid(a: &[Q]) -> Q {
    let n = a.len();
    (0..n).fold(Q::zero(), |t, k| {
        let (x, y) = (&a[k], &a[(k + 1) % n]);
        let d = y * y - x * x;
        let s = x + y;
        t + q(4) * &d * &d / (&s * &s)
    })
}

fn jets(xs: &[Q], j: usize) -> Vec<Jet> {
    xs.iter()
        .enumerate()
        .map(|(k, x)| Jet { value: x.clone(), slope: if k == j { Q::one() } else { Q::zero() } })
        .collect()
}

/// Exact partial derivative of a form of rho in rho_j.
pub fn slope_in_rho(form: fn(&[Jet]) -> Jet, rho: &[Q], j: usize) -> Q {
    form(&jets(rho, j)).slope
}

/// The two first-order coefficients in a_j: of 4 G (top) and of rho_j = a_j^2 (bottom).
pub fn coefficients_in_a(a: &[Q], j: usize) -> (Q, Q) {
    let js = jets(a, j);
    let top = energy_jet(&js).scale(4).slope;
    let bottom = (&js[j] * &js[j]).slope;
    (top, bottom)
}

/// Exact partial derivative of 4 G(a) in rho_j = a_j^2: top over bottom.
pub fn slope_of_energy_in_rho(a: &[Q], j: usize) -> Q {
    let (top, bottom) = coefficients_in_a(a, j);
    top / bottom
}

fn tables(n: usize) -> Vec<Vec<i64>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        out = out
            .into_iter()
            .flat_map(|t| {
                ENTRIES.iter().map(move |&x| {
                    let mut t2 = t.clone();
                    t2.push(x);
                    t2
                })
            })
            .collect();
    }
    out
}

fn refused(ok: bool) -> Value {
    Value::String(if ok { "REFUSED" } else { "NOT REFUSED" }.into())
}

pub fn run() -> Value {
    let moves = moves();
    let mut work_units = 0u64;
    let (mut step_cases, mut step_failures, mut rings) = (0u64, 0u64, 0u64);
    let (mut mid_failures, mut split_failures) = (0u64, 0u64);
    let (mut fwd_pos, mut fwd_neg, mut fwd_zero, mut mean_positive) = (0u64, 0u64, 0u64, 0u64);
    let (mut flat, mut constant, mut flat_not_constant) = (0u64, 0u64, 0u64);
    let (mut slope_cases, mut slope_failures) = (0u64, 0u64);
    let (mut forward_same, mut mean_same) = (0u64, 0u64);
    let (mut fwd_differs_const, mut mean_differs_const) = (0u64, 0u64);
    let (mut cross_cases, mut cross_failures, mut slope_not_integer) = (0u64, 0u64, 0u64);

    for &n in SIZES.iter() {
        for table in tables(n) {
            let a: Vec<Q> = table.iter().map(|&x| q(x)).collect();
            let rho: Vec<Q> = a.iter().map(|x| x * x).collect();
            rings += 1;
            work_units += 1;
            let g = energy(&a);
            for j in 0..n {
                for e in &moves {
                    let mut moved = a.clone();
                    moved[j] = &moved[j] + e;
                    step_cases += 1;
                    if energy(&moved) - &g != q(-2) * e * lap(&a, j) + q(2) * e * e {
                        step_failures += 1;
                    }
                }
            }
            let rho_jets: Vec<Jet> = rho.iter().cloned().map(Jet::constant).collect();
            let f_fwd = form_forward(&rho_jets).value;
            let f_mean = form_mean(&rho_jets).value;
            let four_g = q(4) * &g;
            if form_mid(&a) != four_g {
                mid_failures += 1;
            }
            let mut rem_fwd = Q::zero();
            let mut rem_mean = Q::zero();
            for k in 0..n {
                let (x, y) = (&a[k], &a[(k + 1) % n]);
                let d = y - x;
                rem_fwd += &d * &d * &d * (y + q(3) * x) / (x * x);
                rem_mean += &d * &d * &d * &d / (x * x + y * y);
            }
            rem_mean *= q(-2);
            if &f_fwd - &four_g != rem_fwd || &f_mean - &four_g != rem_mean {
                split_failures += 1;
            }
            if rem_fwd.is_positive() {
                fwd_pos += 1
            } else if rem_fwd.is_negative() {
                fwd_neg += 1
            } else {
                fwd_zero += 1
            }
            if rem_mean.is_positive() {
                mean_positive += 1;
            }
            let is_flat = (0..n).all(|j| lap(&a, j).is_zero());
            let is_constant = table.iter().all(|&x| x == table[0]);
            flat += is_flat as u64;
            constant += is_constant as u64;
            flat_not_constant += (is_flat && !is_constant) as u64;
            for j in 0..n {
                let l = lap(&a, j);
                let target = q(-4) * &l / &a[j];
                slope_cases += 1;
                let slope = slope_of_energy_in_rho(&a, j);
                if slope != target {
                    slope_failures += 1;
                }
                let same_fwd = slope_in_rho(form_forward, &rho, j) == target;
                let same_mean = slope_in_rho(form_mean, &rho, j) == target;
                forward_same += same_fwd as u64;
                mean_same += same_mean as u64;
                if is_constant {
                    fwd_differs_const += (!same_fwd) as u64;
                    mean_differs_const += (!same_mean) as u64;
                }
                // Step 6: integers only on the right of each comparison.
                cross_cases += 1;
                let (top, bottom) = coefficients_in_a(&a, j);
                let product = &slope * &a[j];
                let ok = top.is_integer()
                    && bottom.is_integer()
                    && top == q(-8) * &l
                    && bottom == q(2) * &a[j]
                    && &slope * &bottom == top
                    && product.is_integer()
                    && product == q(-4) * &l;
                if !ok {
                    cross_failures += 1;
                }
                if !slope.is_integer() {
                    slope_not_integer += 1;
                }
            }
        }
    }

    let mut family = Map::new();
    let mut previous: Option<Q> = None;
    let mut shrinking = true;
    for m in [10i64, 100, 1000] {
        let a: Vec<Q> = [0i64, 1, 0, -1].iter().map(|s| q(m + s)).collect();
        let rho: Vec<Q> = a.iter().map(|x| x * x).collect();
        let target = q(-4) * lap(&a, 1) / &a[1];
        let ratio = (slope_in_rho(form_forward, &rho, 1) - &target) / &target;
        family.insert(m.to_string(), Value::String(ratio.to_string()));
        if let Some(p) = &previous {
            if !(ratio.abs() < p.abs()) {
                shrinking = false;
            }
        }
        previous = Some(ratio);
    }

    let negative = json!({
        "forward_equals_4G_on_every_ring": refused(fwd_pos + fwd_neg > 0),
        "forward_remainder_has_one_sign": refused(fwd_pos > 0 && fwd_neg > 0),
        "a_ring_that_is_not_constant_is_flat": refused(flat_not_constant == 0),
        "mean_form_exceeds_4G": refused(mean_positive == 0),
        "ring_step_has_a_further_remainder": refused(step_failures == 0),
        "density_coefficient_is_an_integer_at_every_site": refused(slope_not_integer > 0),
    });
    let all_refused = negative
        .as_object()
        .unwrap()
        .values()
        .all(|v| v == "REFUSED");
    let ok = step_failures == 0
        && mid_failures == 0
        && split_failures == 0
        && slope_failures == 0
        && fwd_differs_const == 0
        && mean_differs_const == 0
        && cross_failures == 0
        && shrinking
        && flat == constant
        && all_refused;

    json!({
        "work_units": work_units,
        "rings": rings,
        "ring_step_cases": step_cases,
        "ring_step_failures": step_failures,
        "mid_form_differs_from_4G": mid_failures,
        "remainder_formula_failures": split_failures,
        "forward_remainder_sign_counts": {"positive": fwd_pos, "negative": fwd_neg, "zero": fwd_zero},
        "mean_remainder_positive": mean_positive,
        "flat_rings": flat,
        "constant_rings": constant,
        "flat_rings_not_constant": flat_not_constant,
        "slope_cases": slope_cases,
        "energy_slope_failures": slope_failures,
        "forward_slope_equals_target": forward_same,
        "mean_slope_equals_target": mean_same,
        "forward_slope_differs_on_constant_rings": fwd_differs_const,
        "mean_slope_differs_on_constant_rings": mean_differs_const,
        "cross_multiplied_cases": cross_cases,
        "cross_multiplied_failures": cross_failures,
        "density_coefficient_not_integer": slope_not_integer,
        "family_relative_difference_at_j1": Value::Object(family),
        "family_shrinks_over_the_three_values": shrinking,
        "negative_cases": negative,
        "verdict": if ok { "PASS" } else { "FAIL" },
    })
}
