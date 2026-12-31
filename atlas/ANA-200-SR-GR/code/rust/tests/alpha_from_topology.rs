//! Bounds for the quarantined archive script 42_alpha_from_topology.py.
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use omega_general_relativity::alpha_from_topology::{
    appendix_a4, codata_2022_alpha_inverse, deficit, four_pi_over_deficit, pi_interval, to_decimal,
};

fn dec(s: &str) -> BigRational {
    let (i, f) = s.split_once('.').unwrap();
    let n: BigInt = format!("{i}{f}").parse().unwrap();
    BigRational::new(n, BigInt::from(10).pow(f.len() as u32))
}

fn ten_pow_neg(k: u32) -> BigRational {
    BigRational::new(BigInt::from(1), BigInt::from(10).pow(k))
}

#[test]
fn pi_is_bracketed_tightly() {
    let pi = pi_interval(40);
    assert!(pi.lo < pi.hi);
    assert!(pi.width() < ten_pow_neg(50));
    assert!(pi.lo > dec("3.14159265358979323846264338327950288419716939937510"));
    assert!(pi.hi < dec("3.14159265358979323846264338327950288419716939937511"));
}

#[test]
fn bounds_shrink_with_more_terms() {
    let a = pi_interval(5);
    let b = pi_interval(10);
    assert!(a.lo <= b.lo && b.hi <= a.hi);
}

#[test]
fn deficit_matches_archive_value() {
    let d = deficit(&pi_interval(40));
    assert!(d.width() < ten_pow_neg(45));
    assert_eq!(to_decimal(&d.lo, 12, false), "0.088109347218");
    assert_eq!(to_decimal(&d.hi, 12, true), "0.088109347219");
}

#[test]
fn four_pi_over_d_matches_archive_value() {
    let v = four_pi_over_deficit(&pi_interval(40));
    assert_eq!(to_decimal(&v.lo, 9, false), "142.622445983");
    assert_eq!(to_decimal(&v.hi, 9, false), "142.622445983");
}

#[test]
fn appendix_value_matches_archive_value() {
    let v = appendix_a4(&pi_interval(40));
    assert_eq!(to_decimal(&v.lo, 12, false), "137.036303775878");
    assert_eq!(to_decimal(&v.hi, 12, false), "137.036303775878");
}

#[test]
fn neither_expression_reproduces_codata_within_ten_thousand_sigma() {
    let (centre, sigma) = codata_2022_alpha_inverse();
    let radius = &sigma * BigRational::from_integer(BigInt::from(10_000));
    let pi = pi_interval(40);
    assert!(four_pi_over_deficit(&pi).excludes_ball(&centre, &radius));
    assert!(appendix_a4(&pi).excludes_ball(&centre, &radius));
}

#[test]
fn appendix_gap_to_codata_is_between_two_and_three_ppm() {
    let (centre, _) = codata_2022_alpha_inverse();
    let v = appendix_a4(&pi_interval(40));
    let rel_lo = (&v.lo - &centre) / &centre;
    let rel_hi = (&v.hi - &centre) / &centre;
    let two_ppm = BigRational::new(BigInt::from(2), BigInt::from(1_000_000));
    let three_ppm = BigRational::new(BigInt::from(3), BigInt::from(1_000_000));
    assert!(rel_lo > two_ppm && rel_hi < three_ppm);
}

#[test]
fn decimal_rounding_is_outward() {
    let third = BigRational::new(BigInt::from(1), BigInt::from(3));
    assert_eq!(to_decimal(&third, 3, false), "0.333");
    assert_eq!(to_decimal(&third, 3, true), "0.334");
    let neg = -third;
    assert_eq!(to_decimal(&neg, 3, false), "-0.334");
    assert_eq!(to_decimal(&neg, 3, true), "-0.333");
}
