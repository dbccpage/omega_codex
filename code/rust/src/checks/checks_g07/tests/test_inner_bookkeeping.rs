//! Checks for `DER-12307` (`WitnessedDifference.InnerBookkeeping`):
//! 1. Exact classification of `M` vs `M'` on all 255 half-integer PSD triples in `[-3, 3]^3` over `[-3, 3]^2`.
//! 2. Fixed-point periods (`Phi_M^2 = id`, `Phi_{M'}^4 = id`), integral partial-inverse walk to `J`,
//!    and forward monoid word counts `[1, 2, 4, 6, 8, 8, 8, 8, 8]`.
//! 3. Constructive 1-probe countermodel (`one_linear_probe_is_insufficient`), mod-3 nonquadratic
//!    counterexample (`11 != 20`), and anisotropic outer-`Mix` + inner-split witness `axisSum(1, 0, 2)`.

use num_rational::Ratio;
use num_traits::Zero;
use omega_codex_kernels::spine::information::gaussian_readout::{axis_sum, mix as mix_g2, swap as swap_g2, ZERO_GI};
use omega_codex_kernels::spine::information::inner_bookkeeping::*;

#[test]
fn psd_box_census_m_vs_mprime_and_bookkeeping_predicates() {
    let mut pts = Vec::new();
    for x in -3i64..=3 {
        for y in -3i64..=3 {
            pts.push((x, y));
        }
    }
    assert_eq!(pts.len(), 49);

    let mut psd_triples = Vec::new();
    for a in 0i128..=6 {
        for b in -6i128..=6 {
            for c in 0i128..=6 {
                let (qa, qb, qc) = (Ratio::new(a, 2), Ratio::new(b, 2), Ratio::new(c, 2));
                if is_psd_triple(qa, qb, qc) {
                    psd_triples.push((qa, qb, qc));
                }
            }
        }
    }
    assert_eq!(psd_triples.len(), 255);

    let two = Ratio::from_integer(2);
    let mut cnt_m = 0usize;
    let mut cnt_mp = 0usize;
    let mut cnt_both = 0usize;
    let mut cnt_j = 0usize;
    let mut cnt_label = 0usize;
    let mut cnt_split = 0usize;
    let mut cnt_cert = 0usize;
    let mut cnt_exch = 0usize;

    for &(a, b, c) in &psd_triples {
        for &z in &pts {
            assert!(q_form(a, b, c, z) >= Q::zero());
        }
        let m_law = pts.iter().all(|&z| q_form(a, b, c, m_op(z)) == two * q_form(a, b, c, z));
        let mp_law = pts.iter().all(|&z| q_form(a, b, c, m_prime_op(z)) == two * q_form(a, b, c, z));
        let j_inv = pts.iter().all(|&z| q_form(a, b, c, j_op(z)) == q_form(a, b, c, z));
        let label_inv = pts.iter().all(|&z| q_form(a, b, c, m_op(z)) == q_form(a, b, c, m_prime_op(z)));
        let inner_split = pts
            .iter()
            .all(|&(m, n)| q_form(a, b, c, (m, n)) == q_form(a, b, c, (m, 0)) + q_form(a, b, c, (0, n)));
        let cert3 = q_form(a, b, c, (1, 1)) == two * q_form(a, b, c, (1, 0))
            && q_form(a, b, c, (1, 1)) == q_form(a, b, c, (1, 0)) + q_form(a, b, c, (0, 1));
        let exch2 = q_form(a, b, c, (0, 1)) + q_form(a, b, c, (0, 0))
            == q_form(a, b, c, (0, 0)) + q_form(a, b, c, (1, 0))
            && q_form(a, b, c, (1, 1)) + q_form(a, b, c, (0, 0))
                == q_form(a, b, c, (1, 0)) + q_form(a, b, c, (1, 0));

        let iso = is_isotropic(a, b, c);
        assert_eq!(m_law, c == a - two * b);
        assert_eq!(mp_law, iso);
        assert_eq!(m_law && mp_law, iso);
        assert_eq!(j_inv, iso);
        assert_eq!(label_inv, a == c);
        assert_eq!(inner_split, b == Q::zero());
        assert_eq!(cert3, iso);
        assert_eq!(exch2, iso);

        let (m1a, m1b, m1c) = phi_m(a, b, c);
        assert_eq!(phi_m(m1a, m1b, m1c), (a, b, c));
        let (p1a, p1b, p1c) = phi_m_prime(a, b, c);
        let (p2a, p2b, p2c) = phi_m_prime(p1a, p1b, p1c);
        let (p3a, p3b, p3c) = phi_m_prime(p2a, p2b, p2c);
        assert_eq!(phi_m_prime(p3a, p3b, p3c), (a, b, c));

        if m_law {
            cnt_m += 1;
        }
        if mp_law {
            cnt_mp += 1;
        }
        if m_law && mp_law {
            cnt_both += 1;
        }
        if j_inv {
            cnt_j += 1;
        }
        if label_inv {
            cnt_label += 1;
        }
        if inner_split {
            cnt_split += 1;
        }
        if cert3 {
            cnt_cert += 1;
        }
        if exch2 {
            cnt_exch += 1;
        }
    }

    assert_eq!(cnt_m, 19);
    assert_eq!(cnt_mp, 7);
    assert_eq!(cnt_both, 7);
    assert_eq!(cnt_j, 7);
    assert_eq!(cnt_label, 49);
    assert_eq!(cnt_split, 49);
    assert_eq!(cnt_cert, 7);
    assert_eq!(cnt_exch, 7);
}

#[test]
fn operator_walk_forward_monoid_and_q_star() {
    assert_eq!(q_star((1, 0)), Ratio::from_integer(3));
    assert_eq!(q_star((0, 1)), Ratio::from_integer(1));
    assert_eq!(q_star((1, 1)), Ratio::from_integer(6));
    assert_eq!(
        q_star(m_prime_op((1, 1))) - Ratio::from_integer(2) * q_star((1, 1)),
        Ratio::from_integer(-8)
    );

    for m in -5..=5 {
        for n in -5..=5 {
            let z = (m, n);
            assert_eq!(m_prime_op(z), k_op(m_op(z)));
            assert_eq!(m_prime_op(z), m_op(d_op(z)));
            let step2 = m_prime_op(m_prime_op(z));
            assert_eq!(step2, (2 * j_op(z).0, 2 * j_op(z).1));
            let step3 = i_in_even(step2).expect("2 J z satisfies parity");
            assert_eq!(step3, m_op(j_op(z)));
            let step4 = i_in_even(step3).expect("M J z satisfies parity");
            assert_eq!(step4, j_op(z));
        }
    }

    let mat_j = [[0i64, -1], [1, 0]];
    let mut sizes = Vec::new();
    for len in 0..=8 {
        let lvl = forward_monoid_level(len);
        sizes.push(lvl.len());
        if len >= 1 {
            assert!(!lvl.contains(&mat_j));
        }
    }
    assert_eq!(sizes, vec![1, 2, 4, 6, 8, 8, 8, 8, 8]);
}

#[test]
fn one_probe_countermodel_mod3_and_g2_anisotropy() {
    for la_i in -4i128..=4 {
        for lb_i in -4i128..=4 {
            let la = Ratio::from_integer(la_i);
            let lb = Ratio::from_integer(lb_i);
            let lc = -la;
            let (a, b, c) = one_probe_countermodel(la, lb, lc);
            assert!(is_strictly_pd(a, b, c));
            assert_eq!(la * a + lb * b + lc * c, Q::zero());
            assert!(!is_isotropic(a, b, c));
        }
    }

    let two = Ratio::from_integer(2);
    for m in -6..=6 {
        for n in -6..=6 {
            let z = (m, n);
            assert!(q_mod3(z) >= Q::zero());
            assert_eq!(q_mod3(m_op(z)), two * q_mod3(z));
            assert_eq!(q_mod3(m_prime_op(z)), two * q_mod3(z));
            assert_eq!(q_mod3(j_op(z)), q_mod3(z));
        }
    }
    assert_eq!(q_mod3((1, 1)), two * q_mod3((1, 0)));
    assert_eq!(q_mod3((1, 1)), q_mod3((1, 0)) + q_mod3((0, 1)));
    assert_eq!(q_mod3((3, 0)) + q_mod3((-1, 0)), Ratio::from_integer(11));
    assert_eq!(two * q_mod3((1, 0)) + two * q_mod3((2, 0)), Ratio::from_integer(20));

    let r_aniso = |s| axis_sum(Ratio::from_integer(1), Q::zero(), two, s);
    for a1 in -2..=2 {
        for a2 in -2..=2 {
            assert_eq!(
                r_aniso(((a1, a2), ZERO_GI)),
                r_aniso(((a1, 0), ZERO_GI)) + r_aniso(((0, a2), ZERO_GI))
            );
            let s = ((a1, a2), (1, -1));
            assert_eq!(r_aniso(mix_g2(s)), two * r_aniso(s));
            assert_eq!(r_aniso(swap_g2(s)), r_aniso(s));
        }
    }
    assert_eq!(r_aniso(((1, 0), ZERO_GI)), Ratio::from_integer(1));
    assert_eq!(r_aniso(((0, 1), ZERO_GI)), two);
}

#[test]
fn i_in_even_is_exact_at_i64_extremes() {
    assert_eq!(i_in_even((i64::MAX, i64::MAX)), Some((i64::MAX, 0)));
    assert_eq!(i_in_even((i64::MIN, i64::MIN)), Some((i64::MIN, 0)));
    assert_eq!(
        i_in_even((i64::MAX, i64::MIN + 1)),
        Some((0, i64::MAX))
    );
    assert_eq!(
        i_in_even((i64::MIN, i64::MAX - 1)),
        Some((-1, i64::MIN + 1))
    );
    assert_eq!(i_in_even((i64::MAX, 0)), None);
    assert_eq!(i_in_even((i64::MIN, -1)), None);
}

fn assert_panics_with<F: FnOnce() + std::panic::UnwindSafe>(f: F, needle: &str) {
    let err = std::panic::catch_unwind(f).expect_err("expected panic");
    let msg = if let Some(s) = err.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = err.downcast_ref::<String>() {
        s.clone()
    } else {
        String::new()
    };
    assert!(
        msg.contains(needle),
        "expected panic containing {needle:?}, got {msg:?}"
    );
}

#[test]
fn i128_and_i64_extremes_do_not_wrap_in_bookkeeping_forms_and_predicates() {
    let msg = "inner_bookkeeping: exact value out of the i64/i128 range";

    // q_star and q_mod3 stop at i64::MIN instead of wrapping 3 * 2^126 or 2 * 2^126 to negative:
    assert_panics_with(|| { let _ = q_star((i64::MIN, 0)); }, msg);
    assert_panics_with(|| { let _ = q_mod3((i64::MIN, 0)); }, msg);
    assert_panics_with(|| { let _ = q_mod3((i64::MIN, i64::MIN)); }, msg);
    // Divisible-by-3 boundary coordinate -(3 * 3_074_457_345_618_258_602) has norm < 2^127:
    let div3 = -9_223_372_036_854_775_806i64;
    assert_eq!(div3.rem_euclid(3), 0);
    assert!(q_mod3((div3, 0)) > Q::zero());

    // Cancelling quadratic form (m - n)^2 at (i64::MIN, i64::MIN) equals 0 without intermediate i128 overflow:
    let one = Ratio::from_integer(1);
    assert_eq!(q_form(one, -one, one, (i64::MIN, i64::MIN)), Q::zero());
    // Fast-path boundary consistency at 1_000_000 and 1_000_001:
    for c in [1_000_000i64, 1_000_001] {
        let expected = Ratio::from_integer(4 * (c as i128) * (c as i128));
        assert_eq!(q_form(one, one, one, (c, c)), expected);
    }

    // is_psd_triple and is_strictly_pd are exact at 2^64 and i128::MAX without wrapping mod 2^128:
    let two64 = Ratio::from_integer(1i128 << 64);
    assert!(!is_psd_triple(
        Ratio::from_integer((1i128 << 64) + 1),
        two64,
        Ratio::from_integer((1i128 << 64) - 2),
    ));
    assert!(is_psd_triple(
        Ratio::from_integer(i128::MAX),
        Ratio::from_integer(i128::MAX),
        Ratio::from_integer(i128::MAX),
    ));
    assert!(is_strictly_pd(
        Ratio::from_integer(i128::MAX),
        Ratio::from_integer(i128::MAX - 1),
        Ratio::from_integer(i128::MAX),
    ));

    // phi_m / phi_m_prime preserve in-range averages at i128::MAX and stop on genuine overflow:
    let max_q = Ratio::from_integer(i128::MAX);
    assert_eq!(phi_m(max_q, Q::zero(), max_q), (max_q, Q::zero(), max_q));
    assert_eq!(phi_m_prime(max_q, Q::zero(), max_q), (max_q, Q::zero(), max_q));
    assert_panics_with(|| { let _ = phi_m(max_q, max_q, max_q); }, msg);

    // one_probe_countermodel rejects i128::MIN + i128::MIN !== 0 (which wrapped to 0 mod 2^128):
    let min_q = Ratio::from_integer(i128::MIN);
    assert!(std::panic::catch_unwind(|| one_probe_countermodel(min_q, Q::zero(), min_q)).is_err());
    // In-range large probe produces a strictly PD anisotropic triple when denominator fits:
    let big_probe = Ratio::from_integer(1i128 << 120);
    let (a, b, c) = one_probe_countermodel(big_probe, big_probe, -big_probe);
    assert!(is_strictly_pd(a, b, c));
    assert!(!is_isotropic(a, b, c));
}
