//! Tests for the discrete Fisher check (former tests/test_check_discrete_fisher.py).
//! FINITE_COMPUTATION at the stated bounds.

use checks_g07::check_discrete_fisher as m;
use checks_g07::pyjson::J;
use m::{q, Jet, Q};
use num_bigint::BigInt;
use num_traits::Signed;
use std::sync::OnceLock;

fn res() -> &'static J {
    static R: OnceLock<J> = OnceLock::new();
    R.get_or_init(m::run)
}

fn int(name: &str) -> i64 {
    match res().get(name) {
        Some(J::Int(n)) => i64::try_from(n.clone()).unwrap(),
        other => panic!("{name}: {other:?}"),
    }
}

fn squares(table: &[i64]) -> Vec<Q> {
    table.iter().map(|x| q(x * x, 1)).collect()
}

fn pow(x: &Q, n: usize) -> Q {
    (0..n).fold(q(1, 1), |p, _| p * x)
}

/// Independent rule: the partial derivative of the forward form written out by hand.
fn forward_slope_closed_form(rho: &[Q], j: usize) -> Q {
    let n = rho.len();
    let (left, here, right) = (&rho[(j + n - 1) % n], &rho[j], &rho[(j + 1) % n]);
    q(2, 1) * (here - left) / left - q(2, 1) * (right - here) / here - pow(&(right - here), 2) / pow(here, 2)
}

/// Independent rule: the partial derivative of the mean form written out by hand.
fn mean_slope_closed_form(rho: &[Q], j: usize) -> Q {
    let n = rho.len();
    let (left, here, right) = (&rho[(j + n - 1) % n], &rho[j], &rho[(j + 1) % n]);
    q(2, 1) * (here - left) * (q(3, 1) * left + here) / pow(&(left + here), 2)
        - q(2, 1) * (right - here) * (here + q(3, 1) * right) / pow(&(here + right), 2)
}

/// Independent rule: for a rational function, f(x + h) - f(x - h) over 2h at two step sizes h
/// and h/2, extrapolated; exact in the limit only, so used as a bound check.
fn difference_quotient_limit(form: fn(&[Q]) -> Q, rho: &[Q], j: usize) -> Q {
    let out: Vec<Q> = [q(1, 1_000_000), q(1, 2_000_000)]
        .iter()
        .map(|h| {
            let (mut up, mut down) = (rho.to_vec(), rho.to_vec());
            up[j] = &up[j] + h;
            down[j] = &down[j] - h;
            (form(&up) - form(&down)) / (q(2, 1) * h)
        })
        .collect();
    (q(4, 1) * &out[1] - &out[0]) / q(3, 1)
}

#[test]
fn verdict() {
    assert_eq!(res().get("verdict"), Some(&J::from("PASS")));
}

#[test]
fn counts() {
    assert_eq!(int("rings"), 27 + 81 + 243 + 729);
    assert_eq!(int("constant_rings"), 12);
    assert_eq!(int("flat_rings"), 12);
    assert_eq!(int("ring_step_cases"), (27 * 3 + 81 * 4 + 243 * 5 + 729 * 6) * m::moves().len() as i64);
    assert_eq!(int("ring_step_failures"), 0);
    let Some(J::Obj(signs)) = res().get("forward_remainder_sign_counts") else { panic!("no sign counts") };
    let total: BigInt = signs.iter().map(|(_, v)| if let J::Int(n) = v { n.clone() } else { panic!() }).sum();
    assert_eq!(total, BigInt::from(int("rings")));
    assert_eq!(res().get("forward_remainder_sign_counts").and_then(|s| s.get("zero")), Some(&J::from(12)));
}

#[test]
fn negative_cases_refused() {
    let Some(J::Obj(neg)) = res().get("negative_cases") else { panic!("no negative cases") };
    assert_eq!(neg.len(), 6);
    assert!(neg.iter().all(|(_, v)| *v == J::from("REFUSED")), "{neg:?}");
}

/// Step 6, the cross-multiplied link: every site checked, none fails, and the slope is a
/// fraction at some sites but not all.
#[test]
fn cross_multiplied_counts() {
    assert_eq!(int("cross_multiplied_cases"), int("slope_cases"));
    assert_eq!(int("slope_cases"), 27 * 3 + 81 * 4 + 243 * 5 + 729 * 6);
    assert_eq!(int("cross_multiplied_failures"), 0);
    assert_eq!(int("density_coefficient_not_integer"), 1332);
    assert_eq!(int("forward_slope_equals_target"), 666);
    assert_eq!(int("mean_slope_equals_target"), 666);
}

/// The witness of `density_coeff_not_integral`: entries 0, 2, 1 in a row (the ring 0, 2, 1 at
/// j = 1). Second difference -3. The slope of 4 G per unit of rho is 6 = 4 d, where d is the
/// coefficient of the Lean statements (one pair sum G, no factor 4): d * 2 = 3, so d = 3/2.
#[test]
fn cross_multiplied_on_the_lean_witness() {
    let a: Vec<Q> = [0, 2, 1].iter().map(|x| q(*x, 1)).collect();
    let l = m::lap(&a, 1);
    assert_eq!(l, q(-3, 1));
    let (top, bottom) = m::coefficients_in_a(&a, 1);
    assert_eq!((top.clone(), bottom.clone()), (q(24, 1), q(4, 1)));
    let slope = top / bottom;
    assert_eq!(&slope * &a[1], q(-4, 1) * &l);
    let d = slope / q(4, 1);
    assert_eq!(d, q(3, 2));
    assert_eq!(&d * q(2, 1), q(3, 1));
    assert!(!d.is_integer());
}

/// A wrong cross-multiplied link (wrong sign, missing factor) must be told from the right one.
#[test]
fn broken_cross_multiplied_links_are_noticed() {
    let a: Vec<Q> = [1, 2, 4].iter().map(|x| q(*x, 1)).collect();
    let slope = m::slope_of_energy_in_rho(&a, 1);
    assert_eq!(&slope * &a[1], q(-4, 1) * m::lap(&a, 1));
    assert_ne!(&slope * &a[1], q(4, 1) * m::lap(&a, 1));
    assert_ne!(&slope * &a[1], q(-2, 1) * m::lap(&a, 1));
    assert_ne!(&slope * &a[1] * &a[1], q(-4, 1) * m::lap(&a, 1));
}

#[test]
fn jet_slopes_against_closed_forms() {
    for table in [&[1, 2, 3][..], &[3, 1, 2, 2], &[2, 5, 1, 7, 3], &[1, 1, 1, 1]] {
        let rho = squares(table);
        for j in 0..rho.len() {
            assert_eq!(m::slope_in_rho(m::form_forward::<Jet>, &rho, j), forward_slope_closed_form(&rho, j), "{table:?} {j}");
            assert_eq!(m::slope_in_rho(m::form_mean::<Jet>, &rho, j), mean_slope_closed_form(&rho, j), "{table:?} {j}");
        }
    }
}

#[test]
fn jet_slopes_against_difference_quotients() {
    let rho = squares(&[2, 5, 1, 7, 3]);
    let tolerance = Q::new(BigInt::from(1), BigInt::from(10).pow(12));
    for j in 0..rho.len() {
        let exact = m::slope_in_rho(m::form_forward::<Jet>, &rho, j);
        assert!((exact - difference_quotient_limit(m::form_forward::<Q>, &rho, j)).abs() < tolerance, "forward {j}");
        let exact = m::slope_in_rho(m::form_mean::<Jet>, &rho, j);
        assert!((exact - difference_quotient_limit(m::form_mean::<Q>, &rho, j)).abs() < tolerance, "mean {j}");
    }
}

#[test]
fn amplitude_slope_is_minus_four_lap_over_a() {
    let a: Vec<Q> = [2, 5, 1, 7, 3].iter().map(|x| q(*x, 1)).collect();
    for j in 0..a.len() {
        assert_eq!(m::slope_of_energy_in_rho(&a, j), q(-4, 1) * m::lap(&a, j) / &a[j]);
    }
}

#[test]
fn ring_step_on_rational_table() {
    let a = vec![q(1, 2), q(7, 3), q(5, 1), q(2, 9)];
    let e = q(-4, 7);
    for j in 0..4 {
        let mut moved = a.clone();
        moved[j] = &moved[j] + &e;
        assert_eq!(m::energy(&moved) - m::energy(&a), q(-2, 1) * &e * m::lap(&a, j) + q(2, 1) * &e * &e);
    }
}

/// A wrong remainder formula and a wrong step formula must be told from the right ones.
#[test]
fn broken_inputs_are_noticed() {
    let a = vec![q(1, 1), q(2, 1), q(4, 1)];
    let rho: Vec<Q> = a.iter().map(|x| x * x).collect();
    let wrong: Q = (0..3).map(|k| (&a[k], &a[(k + 1) % 3])).map(|(x, y)| pow(&(y - x), 3) * (y + q(2, 1) * x) / (x * x)).sum();
    assert_ne!(m::form_forward(&rho) - q(4, 1) * m::energy(&a), wrong);
    let moved = vec![a[0].clone(), &a[1] + q(1, 1), a[2].clone()];
    assert_ne!(m::energy(&moved) - m::energy(&a), q(-2, 1) * m::lap(&a, 1) + q(1, 1));
    assert_ne!(m::form_forward(&rho), q(4, 1) * m::energy(&a));
}
