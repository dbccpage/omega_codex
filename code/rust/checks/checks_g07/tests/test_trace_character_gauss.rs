//! Exact zero-float Rust checks for DER-11517 (`PhaseKernels.TraceCharacterGauss`, discharging OWE-3847).
//!
//! Verifies on exact cyclotomic and finite-field carriers:
//! 1. Uniform trace fibers of exact size `p^(k-1)`, `F_p`-linearity, and Frobenius invariance
//!    `Tr(x^p) = Tr(x)` on both `ExplicitFinField::canonical(q)` and
//!    `FiniteField::with_first_irreducible(p, k)` across `q in {3, 5, 7, 9, 11, 13, 25, 27, 49}`
//!    plus higher prime-power extensions (`GF(81)`, `GF(125)`);
//! 2. Linear character sum dichotomy `sum_x psi(b x) = q [b = 0]` and quadratic Gauss sum norm
//!    `|sum_x psi(a x^2 + b x)|^2 = q` (`a != 0`) cross-checked via
//!    `engine_number_theory::character_sums::verify_character_sum_identities` across
//!    `Cyc12`, `Cyc24`, `Cyc5`, `Cyc28`, `Cyc44`, `Cyc52`, and `Cyc120`;
//! 3. Prime Gauss sum norm `|g_p|^2 = p` and sign law `g_p^2 = (-1)^((p-1)/2) * p` cross-checked
//!    between `omega_codex_kernels::...::gauss` and `engine_number_theory::cyclotomic_field::gauss_sum`;
//! 4. Negative controls: zero-trace degeneracy, incompatible cyclotomic host refusal, and
//!    even-characteristic (`p = 2`: `GF(4)`, `GF(8)`) failure of `|G(a, b)|^2 = q`.

use engine_number_theory::character_sums::{
    additive_character, linear_character_sum, quadratic_gauss_sum, verify_character_sum_identities,
    CyclotomicField,
};
use engine_number_theory::cyclotomic::{Cyc12, Cyc24, Cyc5};
use engine_number_theory::cyclotomic120::Cyc120;
use engine_number_theory::cyclotomic28::Cyc28;
use engine_number_theory::cyclotomic44::Cyc44;
use engine_number_theory::cyclotomic52::Cyc52;
use engine_number_theory::cyclotomic_field::{gauss_sum, CyclotomicNumber};
use engine_number_theory::finite_field::FiniteField;
use engine_number_theory::rational::ri;
use omega_codex_kernels::spine::information::phase_kernels::finite_field_gauss_norm::ExplicitFinField;
use omega_codex_kernels::spine::information::phase_kernels::gauss_norm::gauss;
use omega_codex_kernels::spine::information::phase_kernels::ring::{
    conj, cyclic_mul, cyclotomic, equals_integer,
};

const CANONICAL_ODD_FIELDS: [(usize, usize, usize); 9] = [
    (3, 1, 3),
    (5, 1, 5),
    (7, 1, 7),
    (3, 2, 9),
    (11, 1, 11),
    (13, 1, 13),
    (5, 2, 25),
    (3, 3, 27),
    (7, 2, 49),
];

fn field_pow_explicit(field: &ExplicitFinField, mut base: usize, mut exp: usize) -> usize {
    let mut acc = 1usize;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = field.mul(acc, base);
        }
        exp >>= 1;
        if exp > 0 {
            base = field.mul(base, base);
        }
    }
    acc
}

fn assert_host_identities<F: CyclotomicField + PartialEq + std::fmt::Debug>(p: usize, k: usize, q: usize) {
    let ff = FiniteField::with_first_irreducible(p, k).expect("valid odd prime power");
    assert_eq!(ff.order(), q);
    let cert = verify_character_sum_identities::<F>(&ff).expect("character sum identities hold");
    assert_eq!(cert.field_order, q);
    assert_eq!(cert.linear_sums_checked, q - 1);
    assert_eq!(cert.gauss_sums_checked, (q - 1) * q);

    let zero_sum = linear_character_sum::<F>(&ff, &ff.zero()).expect("b=0 linear sum");
    assert_eq!(zero_sum, F::from_rational(&ri(q as i64)));

    let one = ff.one();
    let g10 = quadratic_gauss_sum::<F>(&ff, &one, &ff.zero()).expect("quad gauss a=1, b=0");
    assert_ne!(g10, F::zero());
}

#[test]
fn trace_fibers_uniform_and_linear_frob_invariant_across_canonical_fields() {
    let mut fiber_checks = 0usize;
    for &(p, k, q) in &CANONICAL_ODD_FIELDS {
        let ef = ExplicitFinField::canonical(q).expect("canonical odd prime-power field");
        assert_eq!(ef.p, p);
        assert_eq!(ef.k, k);
        assert_eq!(ef.q, q);
        let expected_fiber = p.pow((k - 1) as u32);
        assert_eq!(expected_fiber * p, q);

        for r in 0..p {
            let count = (0..q).filter(|&x| ef.trace(x) == r).count();
            assert_eq!(
                count, expected_fiber,
                "ExplicitFinField GF({q}) fiber at residue {r} must have size {expected_fiber}"
            );
            fiber_checks += 1;
        }

        // F_p-additivity and Frobenius invariance Tr(x^p) = Tr(x), plus x^q = x
        for x in 0..q {
            assert_eq!(
                field_pow_explicit(&ef, x, q),
                x,
                "x^q = x failed in ExplicitFinField GF({q}) at x={x}"
            );
            let xp = field_pow_explicit(&ef, x, p);
            assert_eq!(
                ef.trace(xp),
                ef.trace(x),
                "Frobenius trace invariance failed in GF({q}) at x={x}"
            );
            for y in 0..q {
                assert_eq!(
                    ef.trace(ef.add(x, y)),
                    (ef.trace(x) + ef.trace(y)) % p,
                    "trace additivity failed in GF({q}) at ({x}, {y})"
                );
            }
        }

        // Cross-check against engine_number_theory::FiniteField
        let ff = FiniteField::with_first_irreducible(p, k).expect("FiniteField irreducible");
        assert_eq!(ff.order(), q);
        for r in 0..p {
            let count = ff
                .elements()
                .iter()
                .filter(|elem| ff.trace_value(elem).expect("trace_value") == r)
                .count();
            assert_eq!(
                count, expected_fiber,
                "FiniteField GF({q}) fiber at residue {r} must have size {expected_fiber}"
            );
            fiber_checks += 1;
        }
    }

    // Also verify degree-4 GF(81) (p=3, k=4 -> fiber 27) and degree-3 GF(125) (p=5, k=3 -> fiber 25)
    for (p, k, q, expected_fiber) in [(3usize, 4usize, 81usize, 27usize), (5, 3, 125, 25)] {
        let ff = FiniteField::with_first_irreducible(p, k).expect("higher extension");
        assert_eq!(ff.order(), q);
        for r in 0..p {
            let count = ff
                .elements()
                .iter()
                .filter(|elem| ff.trace_value(elem).expect("trace_value") == r)
                .count();
            assert_eq!(count, expected_fiber);
            fiber_checks += 1;
        }
    }

    // 2 * (3+5+7+3+11+13+5+3+7) + (3 + 5) = 2 * 57 + 8 = 122
    assert_eq!(fiber_checks, 122);
}

#[test]
fn trace_character_dichotomy_and_quad_gauss_norm_cross_checked_across_hosts() {
    // ExplicitFinField cyclotomic polynomial checks across all 9 canonical odd prime-power fields
    let mut gauss_pairs = 0usize;
    for &(p, _k, q) in &CANONICAL_ODD_FIELDS {
        let ef = ExplicitFinField::canonical(q).expect("canonical field");
        let phi = cyclotomic(p);
        assert!(equals_integer(&ef.linear_char_sum(0), q as i64, &phi));
        assert!(!equals_integer(&ef.linear_char_sum(0), 0, &phi));
        for b in 1..q {
            assert!(equals_integer(&ef.linear_char_sum(b), 0, &phi));
            assert!(!equals_integer(&ef.linear_char_sum(b), q as i64, &phi));
        }
        for a in 1..q {
            for b in 0..q {
                let nsq = ef.quad_gauss_norm_sq(a, b);
                assert!(equals_integer(&nsq, q as i64, &phi));
                assert!(!equals_integer(&nsq, 0, &phi));
                gauss_pairs += 1;
            }
        }
    }
    let expected_pairs: usize = CANONICAL_ODD_FIELDS.iter().map(|&(_, _, q)| (q - 1) * q).sum();
    assert_eq!(gauss_pairs, expected_pairs);

    // Cross-check engine_number_theory::character_sums across fixed-conductor cyclotomic hosts
    for (k, q) in [(1, 3), (2, 9), (3, 27)] {
        assert_host_identities::<Cyc12>(3, k, q);
        assert_host_identities::<Cyc24>(3, k, q);
        assert_host_identities::<Cyc120>(3, k, q);
    }
    for (k, q) in [(1, 5), (2, 25)] {
        assert_host_identities::<Cyc5>(5, k, q);
        assert_host_identities::<Cyc120>(5, k, q);
    }
    for (k, q) in [(1, 7), (2, 49)] {
        assert_host_identities::<Cyc28>(7, k, q);
    }
    assert_host_identities::<Cyc44>(11, 1, 11);
    assert_host_identities::<Cyc52>(13, 1, 13);
}

#[test]
fn prime_gauss_sum_norm_and_sign_law_cross_checked() {
    let odd_primes = [3usize, 5, 7, 11, 13, 17, 19, 23, 29, 31];
    for &p in &odd_primes {
        let phi = cyclotomic(p);
        let g_poly = gauss(p, 1, 0, 1);
        let norm_poly = cyclic_mul(&g_poly, &conj(&g_poly));
        let sq_poly = cyclic_mul(&g_poly, &g_poly);
        let sign: i64 = if p % 4 == 1 { 1 } else { -1 };

        assert!(equals_integer(&norm_poly, p as i64, &phi));
        assert!(equals_integer(&sq_poly, sign * (p as i64), &phi));
        assert!(!equals_integer(&sq_poly, -sign * (p as i64), &phi));

        let g_cyc = gauss_sum(p, p).expect("cyclotomic gauss_sum");
        let norm_cyc = g_cyc.mul(&g_cyc.conjugate()).expect("norm mul");
        let sq_cyc = g_cyc.mul(&g_cyc).expect("sq mul");
        assert_eq!(
            norm_cyc,
            CyclotomicNumber::from_rational(p, ri(p as i64)).expect("p in Q(zeta_p)")
        );
        assert_eq!(
            sq_cyc,
            CyclotomicNumber::from_rational(p, ri(sign * (p as i64))).expect("+-p in Q(zeta_p)")
        );
    }
}

#[test]
fn control_zero_trace_incompatible_host_and_char2_break_laws() {
    // Control 1: Zero trace map tr_0(x) = 0 on GF(9) gives degenerate fibers (9 at 0, 0 at 1, 2)
    // and fails nontrivial linear character vanishing at b = 1 != 0.
    let gf9 = ExplicitFinField::canonical(9).expect("GF(9)");
    let zero_tr = |_x: usize| 0usize;
    assert_eq!((0..9).filter(|&x| zero_tr(x) == 0).count(), 9);
    assert_eq!((0..9).filter(|&x| zero_tr(x) == 1).count(), 0);
    assert_eq!((0..9).filter(|&x| zero_tr(x) == 2).count(), 0);
    let mut bad_sum = [0i64; 3];
    for x in 0..9 {
        let bx = gf9.mul(1, x);
        bad_sum[zero_tr(bx)] += 1;
    }
    let phi3 = cyclotomic(3);
    assert!(equals_integer(&bad_sum, 9, &phi3));
    assert!(!equals_integer(&bad_sum, 0, &phi3));

    // Control 2: Incompatible cyclotomic host Q(zeta_5) refuses p = 3 additive character on GF(9).
    let ff9 = FiniteField::with_first_irreducible(3, 2).expect("GF(9)");
    assert!(additive_character::<Cyc5>(&ff9, &ff9.one()).is_err());

    // Control 3: Characteristic p = 2 fields GF(4) and GF(8) fail |G(a, b)|^2 = q (2 = 0 in F).
    for q in [4usize, 8] {
        let ef2 = ExplicitFinField::canonical(q).expect("char-2 field");
        let phi2 = cyclotomic(2);
        let nsq = ef2.quad_gauss_norm_sq(1, 0);
        assert!(
            !equals_integer(&nsq, q as i64, &phi2),
            "char-2 GF({q}) must not satisfy odd-characteristic |G(1, 0)|^2 = {q}"
        );
    }
}
