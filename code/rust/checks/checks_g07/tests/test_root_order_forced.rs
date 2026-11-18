//! Checks for DER-11503 (`PhaseKernels.RootOrderForced`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::root_order_forced`).
//!
//! What is compared with what:
//! - cyclotomic polynomials by exact division against known values;
//! - two sites: mass keeping needs `4 | M` (M <= 24); odd prime sites `p` (3 to M = 30,
//!   5 to 20, 7 to 14): mass keeping needs `p | M`, every keeper self-composes and every phase
//!   stays in the order-`p` subgroup;
//! - the p = 5 keepers are exactly the quadratics `a d^2 + b d`;
//! - even sites 4, 6, 8: keepers exist but none self-composes, and phases leave the small
//!   subgroups as `M` grows (the rival `circ(1, 1, 1, -1)` at N = 4).
//!
//! The Lean module decides the small censuses by `decide`; this file runs the larger ranges.

use omega_codex_kernels::spine::information::phase_kernels::ring::{cyclotomic, vanishes};
use omega_codex_kernels::spine::information::phase_kernels::root_order_forced::{census, mass_keep, self_compose};

#[test]
fn cyclotomic_sanity() {
    assert_eq!(cyclotomic(12), vec![1, 0, -1, 0, 1]);
    assert_eq!(cyclotomic(8), vec![1, 0, 0, 0, 1]);
    assert_eq!(cyclotomic(6), vec![1, -1, 1]);
    assert_eq!(cyclotomic(9), vec![1, 0, 0, 1, 0, 0, 1]);
    // five sixth roots can vanish: 1 + z^3 + 1 + z^2 + z^4 = 0
    assert!(vanishes(&[2, 0, 1, 1, 1, 0], &cyclotomic(6)));
}

#[test]
fn two_sites_force_order_four() {
    for m in 1..=24 {
        let expect = if m % 4 == 0 { (2, 0, 0) } else { (0, 0, 0) };
        assert_eq!(census(2, m, 4), expect, "N=2 M={m}");
    }
}

#[test]
fn odd_primes_force_order_p() {
    for &(p, mmax) in &[(3usize, 30usize), (5, 20), (7, 14)] {
        for m in 1..=mmax {
            let e = (p * (p - 1)) as u64;
            let expect = if m % p == 0 { (e, e, 0) } else { (0, 0, 0) };
            assert_eq!(census(p, m, p), expect, "N={p} M={m}");
        }
    }
}

#[test]
fn survivors_at_p5_are_quadratic() {
    let (p, phi) = (5usize, cyclotomic(5));
    let mut found = Vec::new();
    for idx in 0..625usize {
        let c: Vec<usize> = (0..p).map(|x| if x == 0 { 0 } else { idx / 5usize.pow(x as u32 - 1) % 5 }).collect();
        if mass_keep(p, p, &phi, &c) {
            found.push(c);
        }
    }
    let mut quad = Vec::new();
    for a in 1..p {
        for b in 0..p {
            quad.push((0..p).map(|x| (a * x * x + b * x) % p).collect::<Vec<_>>());
        }
    }
    found.sort();
    quad.sort();
    assert_eq!(found, quad);
}

#[test]
fn even_sites_never_self_compose() {
    let n4: Vec<u64> = (1..=16).map(|m| census(4, m, 8).0).collect();
    assert_eq!(n4, vec![0, 4, 0, 8, 0, 12, 0, 16, 0, 20, 0, 24, 0, 28, 0, 32]);
    for m in 1..=16 {
        assert_eq!(census(4, m, 8).1, 0, "N=4 M={m}");
    }
    let n6: Vec<u64> = (1..=12).map(|m| census(6, m, 12).0).collect();
    assert_eq!(n6, vec![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12]);
    assert_eq!(census(6, 12, 12).1, 0);
    let n8: Vec<u64> = (1..=8).map(|m| census(8, m, 16).0).collect();
    assert_eq!(n8, vec![0, 0, 0, 32, 0, 0, 0, 64]);
    for m in 1..=8 {
        assert_eq!(census(8, m, 16).1, 0, "N=8 M={m}");
    }
    // the rival at N = 4: circ(1, 1, 1, -1) keeps mass and does not self-compose
    assert!(mass_keep(4, 2, &cyclotomic(2), &[0, 0, 0, 1]));
    assert!(!self_compose(4, 2, &cyclotomic(2), &[0, 0, 0, 1]));
}

#[test]
fn even_sites_do_not_confine_the_phase() {
    // N = 2: mass keeping needs 4 | M and every phase stays in the order-4 subgroup.
    assert_eq!(census(2, 8, 4), (2, 0, 0));
    assert_eq!(census(2, 16, 4), (2, 0, 0));
    // N = 4: mass keeping needs only 2 | M, and phases leave the order-2 subgroup as M grows.
    assert_eq!(census(4, 8, 2), (16, 0, 12));
    assert_eq!(census(4, 16, 8), (32, 0, 16));
    // N = 8: mass keeping needs 4 | M for M <= 8, but at M = 8 half the kernels use order-8 phases.
    assert_eq!(census(8, 8, 4), (64, 0, 32));
}
