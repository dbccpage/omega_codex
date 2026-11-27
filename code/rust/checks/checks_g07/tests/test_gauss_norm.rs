//! Checks for DER-11501 (`PhaseKernels.GaussNorm`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::gauss_norm`).
//!
//! What is compared with what:
//! - `G G- = p` in `Z[z]` for every odd prime p <= 31, every `a != 0` and every `b`, zero read
//!   as divisibility by `Phi_p` computed by exact division;
//! - the sign law `g_p^2 = (-1)^((p-1)/2) p`, which the Lean module does not prove;
//! - controls for each term: `a = 0`, `p = 2`, and the composite modulus 9 with `a = 3`;
//! - the Lean fixture in `F_7` with `z = 2` of order 3.

use omega_codex_kernels::spine::information::phase_kernels::gauss_norm::{gauss, norm, ODD_PRIMES_TO_31};
use omega_codex_kernels::spine::information::phase_kernels::ring::{cyclic_mul, cyclotomic, equals_integer, md};

#[test]
fn cyclotomic_polynomials_known_values() {
    assert_eq!(cyclotomic(1), vec![-1, 1]);
    assert_eq!(cyclotomic(2), vec![1, 1]);
    assert_eq!(cyclotomic(3), vec![1, 1, 1]);
    assert_eq!(cyclotomic(4), vec![1, 0, 1]);
    assert_eq!(cyclotomic(9), vec![1, 0, 0, 1, 0, 0, 1]);
    assert_eq!(cyclotomic(12), vec![1, 0, -1, 0, 1]);
}

#[test]
fn norm_is_p_for_every_odd_prime_up_to_31() {
    let mut cases = 0;
    for &p in ODD_PRIMES_TO_31.iter() {
        let phi = cyclotomic(p);
        let pi = p as i64;
        for a in 1..pi {
            for b in 0..pi {
                assert!(equals_integer(&norm(p, a, b), pi, &phi), "p={p} a={a} b={b}");
                cases += 1;
            }
        }
    }
    assert_eq!(cases, ODD_PRIMES_TO_31.iter().map(|&p| (p - 1) * p).sum::<usize>());
}

#[test]
fn sign_law_checked_up_to_31() {
    // Not proved in Lean: g_p^2 = (-1)^((p-1)/2) p, so g_p^2 = p iff p = 1 mod 4.
    for &p in ODD_PRIMES_TO_31.iter() {
        let phi = cyclotomic(p);
        let g = gauss(p, 1, 0, 1);
        let sign = if p % 4 == 1 { 1 } else { -1 };
        let sq = cyclic_mul(&g, &g);
        assert!(equals_integer(&sq, sign * p as i64, &phi), "p={p}");
        assert!(!equals_integer(&sq, -sign * p as i64, &phi), "p={p}");
    }
}

#[test]
fn control_a_zero_breaks_the_norm() {
    // The term a != 0 mod p is needed: a = 0 gives p^2 (b = 0) or 0 (b != 0).
    for &p in ODD_PRIMES_TO_31.iter() {
        let phi = cyclotomic(p);
        let pi = p as i64;
        assert!(equals_integer(&norm(p, 0, 0), pi * pi, &phi));
        assert!(!equals_integer(&norm(p, 0, 0), pi, &phi));
        assert!(equals_integer(&norm(p, 0, 1), 0, &phi));
        assert!(!equals_integer(&norm(p, pi, 0), pi, &phi));
    }
}

#[test]
fn control_p_two_breaks_the_norm() {
    // The term "p odd" is needed: at N = 2, z = -1, G(1, 0) = 1 + z = 0.
    let phi = cyclotomic(2);
    assert!(equals_integer(&norm(2, 1, 0), 0, &phi));
    assert!(!equals_integer(&norm(2, 1, 0), 2, &phi));
}

#[test]
fn control_composite_modulus_with_shared_factor() {
    // The prime term is needed: N = 9, a = 3 gives G = 3 + 6 z^3 and G G- = 27, not 9.
    let phi = cyclotomic(9);
    assert_eq!(gauss(9, 3, 0, 1), vec![3, 0, 0, 6, 0, 0, 0, 0, 0]);
    assert!(equals_integer(&norm(9, 3, 0), 27, &phi));
    assert!(!equals_integer(&norm(9, 3, 0), 9, &phi));
}

#[test]
fn ring_identity_also_holds_in_f7() {
    // G G- = p is a ring identity, so it also holds in F_7 with z = 2 of order 3 (the Lean
    // fixture). Reading G- as conj G, and the product as |G|^2, needs the characteristic-zero
    // carrier with conj z = z^(-1); that reading is a term.
    let pw: Vec<i64> = (0..3).map(|j| 2i64.pow(j) % 7).collect();
    let g: i64 = (0..3).map(|x: i64| pw[md(x * x + x, 3)]).sum::<i64>() % 7;
    let gb: i64 = (0..3).map(|x: i64| pw[md(-(x * x + x), 3)]).sum::<i64>() % 7;
    assert_eq!((g * gb) % 7, 3);
}
