//! Tests of the Rust finite check of DER-336. FINITE_COMPUTATION at the stated bounds.
//! Ported from tests/test_check_discrete_fisher.py, plus the cross-multiplied comparison.

use check_discrete_fisher::*;
use num_traits::{One, Signed, Zero};
use serde_json::Value;
use std::sync::OnceLock;

fn res() -> &'static Value {
    static R: OnceLock<Value> = OnceLock::new();
    R.get_or_init(run)
}

fn qs(xs: &[i64]) -> Vec<Q> {
    xs.iter().map(|&x| q(x)).collect()
}

fn sq(xs: &[i64]) -> Vec<Q> {
    xs.iter().map(|&x| q(x * x)).collect()
}

/// Independent rule: the partial derivative of the forward form written out by hand.
fn forward_slope_closed_form(rho: &[Q], j: usize) -> Q {
    let n = rho.len();
    let (l, h, r) = (&rho[(j + n - 1) % n], &rho[j], &rho[(j + 1) % n]);
    q(2) * (h - l) / l - q(2) * (r - h) / h - (r - h) * (r - h) / (h * h)
}

/// Independent rule: the partial derivative of the mean form written out by hand.
fn mean_slope_closed_form(rho: &[Q], j: usize) -> Q {
    let n = rho.len();
    let (l, h, r) = (&rho[(j + n - 1) % n], &rho[j], &rho[(j + 1) % n]);
    q(2) * (h - l) * (q(3) * l + h) / ((l + h) * (l + h))
        - q(2) * (r - h) * (h + q(3) * r) / ((h + r) * (h + r))
}

fn value_of(form: fn(&[Jet]) -> Jet, rho: &[Q]) -> Q {
    let js: Vec<Jet> = rho.iter().cloned().map(Jet::constant).collect();
    form(&js).value
}

/// Independent rule: symmetric difference quotients at h and h/2, extrapolated.
fn difference_quotient_limit(form: fn(&[Jet]) -> Jet, rho: &[Q], j: usize) -> Q {
    let mut out = vec![];
    for h in [frac(1, 1_000_000), frac(1, 2_000_000)] {
        let (mut up, mut down) = (rho.to_vec(), rho.to_vec());
        up[j] = &up[j] + &h;
        down[j] = &down[j] - &h;
        out.push((value_of(form, &up) - value_of(form, &down)) / (q(2) * &h));
    }
    (q(4) * &out[1] - &out[0]) / q(3)
}

fn n(key: &str) -> u64 {
    res()[key].as_u64().unwrap()
}

#[test]
fn verdict() {
    assert_eq!(res()["verdict"], "PASS");
}

#[test]
fn counts() {
    assert_eq!(n("rings"), 27 + 81 + 243 + 729);
    assert_eq!(n("constant_rings"), 12);
    assert_eq!(n("flat_rings"), 12);
    let sites: u64 = [3u64, 4, 5, 6].iter().map(|&k| 3u64.pow(k as u32) * k).sum();
    assert_eq!(n("ring_step_cases"), sites * moves().len() as u64);
    assert_eq!(n("ring_step_failures"), 0);
    let s = &res()["forward_remainder_sign_counts"];
    let total: u64 = ["positive", "negative", "zero"].iter().map(|k| s[*k].as_u64().unwrap()).sum();
    assert_eq!(total, n("rings"));
    assert_eq!(s["zero"], 12);
    assert_eq!(s["positive"], 925);
    assert_eq!(s["negative"], 143);
    assert_eq!(n("slope_cases"), sites);
    assert_eq!(n("forward_slope_equals_target"), 666);
    assert_eq!(n("mean_slope_equals_target"), 666);
}

#[test]
fn cross_multiplied_counts() {
    assert_eq!(n("cross_multiplied_cases"), n("slope_cases"));
    assert_eq!(n("cross_multiplied_failures"), 0);
    let not_integer = n("density_coefficient_not_integer");
    assert!(not_integer > 0 && not_integer < n("slope_cases"));
    assert_eq!(not_integer, 1332);
}

#[test]
fn family_fractions() {
    let f = &res()["family_relative_difference_at_j1"];
    assert_eq!(f["10"], "7111/532400");
    assert_eq!(f["100"], "6105601/41212040000");
    assert_eq!(f["1000"], "6010506001/4012012004000000");
    assert_eq!(res()["family_shrinks_over_the_three_values"], true);
}

#[test]
fn negative_cases_refused() {
    let nc = res()["negative_cases"].as_object().unwrap();
    assert_eq!(nc.len(), 6);
    assert!(nc.values().all(|v| v == "REFUSED"), "{nc:?}");
}

#[test]
fn jet_slopes_against_closed_forms() {
    for table in [&[1, 2, 3][..], &[3, 1, 2, 2], &[2, 5, 1, 7, 3], &[1, 1, 1, 1]] {
        let rho = sq(table);
        for j in 0..rho.len() {
            assert_eq!(slope_in_rho(form_forward, &rho, j), forward_slope_closed_form(&rho, j));
            assert_eq!(slope_in_rho(form_mean, &rho, j), mean_slope_closed_form(&rho, j));
        }
    }
}

#[test]
fn jet_slopes_against_difference_quotients() {
    let rho = sq(&[2, 5, 1, 7, 3]);
    for form in [form_forward as fn(&[Jet]) -> Jet, form_mean] {
        for j in 0..rho.len() {
            let exact = slope_in_rho(form, &rho, j);
            let near = difference_quotient_limit(form, &rho, j);
            assert!((exact - near).abs() < frac(1, 1_000_000_000_000));
        }
    }
}

#[test]
fn amplitude_slope_is_minus_four_lap_over_a() {
    let a = qs(&[2, 5, 1, 7, 3]);
    for j in 0..a.len() {
        assert_eq!(slope_of_energy_in_rho(&a, j), q(-4) * lap(&a, j) / &a[j]);
    }
}

/// The cross-multiplied link on the witness of `density_coeff_not_integral`: entries 0, 2, 1
/// in a row (the ring 0, 2, 1 has these neighbours at j = 1). The second difference is -3.
/// The slope of 4 G per unit of rho is 6 = 4 d, where d is the coefficient of the Lean
/// statements (one pair sum, no factor 4): d * 2 = 3, so d = 3/2 is not an integer.
#[test]
fn cross_multiplied_on_the_witness() {
    let a = qs(&[0, 2, 1]);
    let l = lap(&a, 1);
    assert_eq!(l, q(-3));
    let (top, bottom) = coefficients_in_a(&a, 1);
    assert_eq!(top, q(24));
    assert_eq!(bottom, q(4));
    let slope = top.clone() / bottom.clone();
    assert_eq!(&slope * &a[1], q(-4) * &l);
    let d = slope / q(4);
    assert_eq!(d, frac(3, 2));
    assert_eq!(&d * q(2), q(3));
    assert!(!d.is_integer());
}

#[test]
fn ring_step_on_rational_table() {
    let a = vec![frac(1, 2), frac(7, 3), q(5), frac(2, 9)];
    let e = frac(-4, 7);
    for j in 0..4 {
        let mut moved = a.clone();
        moved[j] = &moved[j] + &e;
        assert_eq!(energy(&moved) - energy(&a), q(-2) * &e * lap(&a, j) + q(2) * &e * &e);
    }
}

/// A wrong remainder formula, a wrong step formula and a wrong cross-multiplied link must be
/// told from the right ones.
#[test]
fn broken_inputs_are_noticed() {
    let a = qs(&[1, 2, 4]);
    let rho: Vec<Q> = a.iter().map(|x| x * x).collect();
    let mut wrong = Q::zero();
    for k in 0..3 {
        let (x, y) = (&a[k], &a[(k + 1) % 3]);
        wrong += (y - x) * (y - x) * (y - x) * (y + q(2) * x) / (x * x);
    }
    assert_ne!(value_of(form_forward, &rho) - q(4) * energy(&a), wrong);
    let moved = vec![a[0].clone(), &a[1] + Q::one(), a[2].clone()];
    assert_ne!(energy(&moved) - energy(&a), q(-2) * lap(&a, 1) + q(1));
    assert_ne!(value_of(form_forward, &rho), q(4) * energy(&a));
    let slope = slope_of_energy_in_rho(&a, 1);
    assert_ne!(&slope * &a[1], q(4) * lap(&a, 1));
    assert_ne!(&slope * &a[1], q(-2) * lap(&a, 1));
    assert!(!slope.is_zero());
}
