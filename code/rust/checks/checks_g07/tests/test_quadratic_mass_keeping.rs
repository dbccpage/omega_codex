//! Checks for DER-11500 (`PhaseKernels.QuadraticMassKeeping`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::quadratic_mass_keeping`).
//!
//! What is compared with what:
//! - all `p^p` cost tables at p = 3, 5, 7: mass keeping holds exactly for the quadratic tables;
//! - the prime reading of zero (all counts equal) against reduction modulo `Phi_p`, every table
//!   at p = 5;
//! - the plane-wave law as an identity of count vectors, p = 3, 5, 7, 11 (general cost to 7);
//! - controls: the doubled spatial factor of an earlier draft, the cubic `d^3` at p = 7, and
//!   the composite modulus 9, where mass keeping holds exactly when `3` does not divide `alpha`.
//!
//! Finite checks are evidence for the cases run; the statement for every odd prime is the Lean
//! module.

use omega_codex_kernels::spine::information::phase_kernels::quadratic_mass_keeping::{
    census, gauss_counts, inverse_of_four_a, keeps_mass, keeps_mass_cyclotomic, plane_wave_lhs,
    plane_wave_rhs, quadratic, quadratic_tables,
};
use omega_codex_kernels::spine::information::phase_kernels::ring::{
    cyclotomic, eq_prime, md, rotate, vanishes,
};

#[test]
fn census_p3_p5_p7_mass_keeping_iff_quadratic() {
    assert_eq!(census(3), (27, 18, 18, 0, 0));
    assert_eq!(census(5), (3125, 100, 100, 0, 0));
    assert_eq!(census(7), (823543, 294, 294, 0, 0));
}

#[test]
fn prime_reading_of_zero_agrees_with_cyclotomic_reduction_at_p5() {
    let p = 5usize;
    let mut c = vec![0usize; p];
    for code in 0..p.pow(p as u32) {
        let mut r = code;
        for slot in c.iter_mut() {
            *slot = r % p;
            r /= p;
        }
        assert_eq!(keeps_mass(&c, p), keeps_mass_cyclotomic(&c, p), "c={c:?}");
    }
}

#[test]
fn quadratic_count_is_p_squared_times_p_minus_one() {
    for p in [3usize, 5, 7, 11, 13] {
        let q = quadratic_tables(p);
        assert_eq!(q.len(), p * p * (p - 1));
        assert!(q.iter().all(|t| keeps_mass(t, p)), "p={p}");
    }
}

#[test]
fn plane_wave_law_p3_p5_p7_p11() {
    for (p, expect) in [(3usize, 2 * 9), (5, 4 * 25), (7, 6 * 49), (11, 10 * 121)] {
        let pi = p as i64;
        let mut checked = 0;
        for a in 1..pi {
            for k in 0..pi {
                for y in 0..pi {
                    assert_eq!(plane_wave_lhs(p, a, 0, 0, k, y), plane_wave_rhs(p, a, 0, 0, k, y), "p={p} a={a} k={k} y={y}");
                    checked += 1;
                }
            }
        }
        assert_eq!(checked, expect);
    }
}

#[test]
fn plane_wave_law_general_cost_p3_p5_p7() {
    // (K e_k)(y) = G(a) z^(ky + e - w(k + b)^2): the vector form is K e_k = G(a) z^(e - w(k+b)^2) e_k.
    for p in [3usize, 5, 7] {
        let pi = p as i64;
        let mut checked = 0;
        for a in 1..pi {
            for b in 0..pi {
                for e in 0..pi {
                    for k in 0..pi {
                        for y in 0..pi {
                            assert_eq!(plane_wave_lhs(p, a, b, e, k, y), plane_wave_rhs(p, a, b, e, k, y));
                            checked += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(checked, (p - 1) * p.pow(4));
    }
}

#[test]
fn doubled_spatial_factor_is_wrong() {
    // An earlier draft printed K e_k = G(a) z^(ky - wk^2) e_k, which puts the spatial factor in
    // twice: component G(a) z^(2ky - wk^2). That disagrees with the true component exactly when
    // p does not divide ky.
    for p in [3usize, 5, 7] {
        let pi = p as i64;
        for a in 1..pi {
            let w = inverse_of_four_a(a, pi);
            let g = gauss_counts(p, a);
            for k in 0..pi {
                for y in 0..pi {
                    let lhs = plane_wave_lhs(p, a, 0, 0, k, y);
                    let doubled = rotate(&g, md(2 * k * y - w * k * k, pi));
                    assert_eq!(eq_prime(&lhs, &doubled), md(k * y, pi) == 0, "p={p} a={a} k={k} y={y}");
                }
            }
        }
    }
    // p = 3, a = k = y = 1: the true value is 1 + 2z.
    assert_eq!(plane_wave_lhs(3, 1, 0, 0, 1, 1), vec![1, 2, 0]);
}

#[test]
fn rival_cubic_fails_at_p7() {
    let cubic: Vec<usize> = (0..7i64).map(|d| md(d * d * d, 7)).collect();
    assert!(!keeps_mass(&cubic, 7));
    assert!(keeps_mass(&quadratic(7, 1, 0, 0), 7));
}

#[test]
fn n9_keeps_mass_iff_3_does_not_divide_alpha() {
    // A composite modulus does not by itself break mass keeping: what breaks it is 3 | 2 alpha.
    for alpha in 0..9i64 {
        for beta in 0..9i64 {
            assert_eq!(keeps_mass_cyclotomic(&quadratic(9, alpha, beta, 0), 9), alpha % 3 != 0, "alpha={alpha} beta={beta}");
        }
    }
}

#[test]
fn n9_alpha_3_rows_0_3_pair_to_9() {
    // alpha = 3: rows 0 and 3 pair to sum_x z^(3(x-3)^2 - 3x^2) = nine terms z^0 = 9, not 0.
    let mut n = vec![0i64; 9];
    for x in 0..9i64 {
        n[md(3 * (x - 3) * (x - 3) - 3 * x * x, 9)] += 1;
    }
    assert_eq!(n, vec![9, 0, 0, 0, 0, 0, 0, 0, 0]);
    assert!(!vanishes(&n, &cyclotomic(9)));
}
