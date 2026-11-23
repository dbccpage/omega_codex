//! Exact Rust verification checks for `PhaseKernels.FiniteFieldGaussNorm`
//! (Slice 1 port of GRH `GaussSumModulusOfLattice.gauss_abs`; checks Gram identities in `OWE-3003`,
//! discharges `OWE-3127`, and covers the prime-power / linear-character portion of `OWE-3123`).

use omega_codex_kernels::spine::information::phase_kernels::finite_field_gauss_norm::{
    cyclic_group_gauss_norm_and_radical, ExplicitFinField,
};
use omega_codex_kernels::spine::information::phase_kernels::ring::{cyclotomic, equals_integer};

#[test]
fn odd_prime_and_prime_power_fields_mub_and_gauss_norm() {
    // Covers every field named in OWE-3127 (3,5,7,9,11,13,25,27) plus OWE-3004 (49).
    for q in [3usize, 5, 7, 9, 11, 13, 25, 27, 49] {
        let field = ExplicitFinField::canonical(q).expect("canonical field must construct");
        assert_eq!(field.q, q);
        assert_ne!(field.add(1, 1), 0, "field q={q} must have odd characteristic");
        let (gauss_cases, mub_pairs) = field
            .verify_complete_mub_suite()
            .expect("complete MUB & Gauss-sum suite must pass");
        assert_eq!(gauss_cases, (q - 1) * q);
        assert!(mub_pairs > 0);
    }
}

#[test]
fn control_a_zero_breaks_gauss_norm_on_prime_powers() {
    for q in [9usize, 25, 27] {
        let field = ExplicitFinField::canonical(q).expect("field");
        let phi = cyclotomic(field.p);
        let qi = q as i64;
        // a = 0, b = 0 -> |G(0,0)|^2 = q^2 != q
        let ns00 = field.quad_gauss_norm_sq(0, 0);
        assert!(equals_integer(&ns00, qi * qi, &phi));
        assert!(!equals_integer(&ns00, qi, &phi));
        // a = 0, b = 1 -> |G(0,1)|^2 = 0 != q
        let ns01 = field.quad_gauss_norm_sq(0, 1);
        assert!(equals_integer(&ns01, 0, &phi));
        assert!(!equals_integer(&ns01, qi, &phi));
    }
}

#[test]
fn control_even_characteristic_gf4_and_gf8_break_gauss_norm() {
    // Dropping "2 != 0" breaks |G(a,b)|^2 = q: in char 2, x -> a x^2 + b x is additive,
    // so G(a, b) is either 0 or q, hence |G(a, b)|^2 is 0 or q^2, never q.
    for q in [4usize, 8] {
        let field = ExplicitFinField::canonical(q).expect("char-2 field");
        assert_eq!(field.add(1, 1), 0, "q={q} must have characteristic 2");
        let phi = cyclotomic(field.p);
        let qi = q as i64;
        for a in 1..q {
            for b in 0..q {
                let ns = field.quad_gauss_norm_sq(a, b);
                assert!(
                    !equals_integer(&ns, qi, &phi),
                    "char-2 field q={q} unexpectedly gave |G({a},{b})|^2 = {q}"
                );
                assert!(
                    equals_integer(&ns, 0, &phi) || equals_integer(&ns, qi * qi, &phi),
                    "char-2 field q={q} must yield 0 or q^2"
                );
            }
        }
    }
}

#[test]
fn control_degenerate_radical_matches_gauss_abs_radical_formula() {
    // Mirrors Lean theorem `z9_degenerate_radical_norm_27`:
    // on Z/9 with a = 3, b = 0, rad(B) = 3Z/9Z has size 3, so |G|^2 = 9 * 3 = 27 != 9.
    let (ns, rad) = cyclic_group_gauss_norm_and_radical(9, 3, 0);
    let phi9 = cyclotomic(9);
    assert_eq!(rad, 3);
    assert!(equals_integer(&ns, 27, &phi9));
    assert!(!equals_integer(&ns, 9, &phi9));

    // The same radical gives zero if the linear phase is nontrivial on it.
    let (ns_nontrivial, rad_nontrivial) = cyclic_group_gauss_norm_and_radical(9, 3, 1);
    assert_eq!(rad_nontrivial, 3);
    assert!(equals_integer(&ns_nontrivial, 0, &phi9));

    // Also check Z/15 with a = 5 (|rad| = 5 -> |G|^2 = 15 * 5 = 75)
    let (ns15, rad15) = cyclic_group_gauss_norm_and_radical(15, 5, 0);
    let phi15 = cyclotomic(15);
    assert_eq!(rad15, 5);
    assert!(equals_integer(&ns15, 75, &phi15));
    assert!(!equals_integer(&ns15, 15, &phi15));
}

#[test]
fn reducible_polynomial_is_rejected_fail_closed() {
    // x^2 - 1 = x^2 + 2 over F_3 is reducible (x - 1)(x + 1), so ExplicitFinField::from_poly must fail.
    let err = ExplicitFinField::from_poly(3, &[2, 0, 1]).unwrap_err();
    assert!(err.contains("not irreducible"));
}

#[test]
fn cyclic_group_gauss_norm_overflow_safe_for_extreme_i64() {
    // Regression for P2: i64::MAX = 1 (mod 3), so (3, i64::MAX, 0) must match (3, 1, 0)
    // with radical size 1 and squared norm 3 (without panicking in debug or wrapping to 0 in release).
    let phi3 = cyclotomic(3);
    let (ns_max, rad_max) = cyclic_group_gauss_norm_and_radical(3, i64::MAX, 0);
    let (ns_one, rad_one) = cyclic_group_gauss_norm_and_radical(3, 1, 0);
    assert_eq!(rad_max, 1);
    assert_eq!(rad_max, rad_one);
    assert_eq!(ns_max, ns_one);
    assert!(equals_integer(&ns_max, 3, &phi3));

    // Also verify i64::MIN and mixed extreme coefficients across moduli 3 and 9.
    for &(n, a, b) in &[
        (3usize, i64::MIN, i64::MAX),
        (3usize, i64::MAX, i64::MIN),
        (9usize, i64::MAX, i64::MIN),
        (9usize, i64::MIN, i64::MAX),
    ] {
        let a_red = (a as i128).rem_euclid(n as i128) as i64;
        let b_red = (b as i128).rem_euclid(n as i128) as i64;
        assert_eq!(
            cyclic_group_gauss_norm_and_radical(n, a, b),
            cyclic_group_gauss_norm_and_radical(n, a_red, b_red),
            "n={n} a={a} b={b}"
        );
    }
}
