//! Exact verification tests for `omega_codex_kernels::spine::information::operational_inner_splitting`
//! (`DER-12308`, mirroring `fm/lean/Math/WitnessedDifference/OperationalInnerSplitting.lean`).

use num_rational::Ratio;
use omega_codex_kernels::spine::information::inner_bookkeeping::{
    is_isotropic, is_psd_triple, m_op, q_form, q_star, Q,
};
use omega_codex_kernels::spine::information::operational_inner_splitting::{
    add_pair, archimedean_escape_witness, inner_swap_on_box, mix_phase_neg, mix_phase_pos,
    mix_real, norm_sq_pair, polar_pair_qform, probe_indep_on_box, q_bilin, slot_disjoint,
    slot_sign_flip_on_box, smul_pair, sub_pair,
};

#[test]
fn five_way_operational_equivalence_and_reciprocity_across_psd_box() {
    let zero = Ratio::from_integer(0);
    let two = Ratio::from_integer(2);
    let mut psd_count = 0usize;
    let mut split_count = 0usize;
    let mut iso_via_swap_count = 0usize;

    for ka in 0..=6i128 {
        for kb in -6..=6i128 {
            for kc in 0..=6i128 {
                let a = Ratio::new(ka, 2);
                let b = Ratio::new(kb, 2);
                let c = Ratio::new(kc, 2);
                if !is_psd_triple(a, b, c) {
                    continue;
                }
                psd_count += 1;

                // 1. Par1 unit-split vs polar identity: 2*(q(1,1) - q(1,0) - q(0,1)) == polar((1,0),(0,1))
                let lhs = two
                    * (q_form(a, b, c, (1, 1))
                        - (q_form(a, b, c, (1, 0)) + q_form(a, b, c, (0, 1))));
                let pol = polar_pair_qform(a, b, c, (1, 0), (0, 1));
                assert_eq!(lhs, pol);

                // 2. Five non-complex operational conditions all coincide with B == 0:
                let c_unit_split = q_form(a, b, c, (1, 1))
                    == q_form(a, b, c, (1, 0)) + q_form(a, b, c, (0, 1));
                let mut c_disjoint = true;
                for x1 in -2..=2i64 {
                    for x2 in -2..=2i64 {
                        for y1 in -2..=2i64 {
                            for y2 in -2..=2i64 {
                                let x = (x1, x2);
                                let y = (y1, y2);
                                if slot_disjoint(x, y)
                                    && q_form(a, b, c, add_pair(x, y))
                                        != q_form(a, b, c, x) + q_form(a, b, c, y)
                                {
                                    c_disjoint = false;
                                }
                            }
                        }
                    }
                }
                let c_sign_flip = slot_sign_flip_on_box(a, b, c, 3);
                let c_polar_zero = pol == zero;
                // Bound 15 covers the constructive Archimedean escape r = (|gn| + 1) * bd on this half-integer box:
                let c_probe_indep = probe_indep_on_box(a, b, c, (1, 0), (0, 1), 16);
                let b_zero = b == zero;

                assert_eq!(c_unit_split, b_zero);
                assert_eq!(c_disjoint, b_zero);
                assert_eq!(c_sign_flip, b_zero);
                assert_eq!(c_polar_zero, b_zero);
                assert_eq!(c_probe_indep, b_zero);
                if b_zero {
                    split_count += 1;
                } else {
                    // Explicit constructive Archimedean witness check when B != 0:
                    let (p, r) = archimedean_escape_witness(b, c).expect("B != 0 has escape");
                    assert!(r > 0);
                    let rr = Ratio::from_integer((r * r) as i128);
                    let comb = add_pair(smul_pair(r, (1, 0)), smul_pair(p, (0, 1)));
                    assert!(q_form(a, b, c, comb) < rr * q_form(a, b, c, (1, 0)));
                }

                // 3. InnerDisjointAdditive + InnerSwap iff Isotropic:
                let swap_ok = inner_swap_on_box(a, b, c, 3);
                assert_eq!(c_disjoint && swap_ok, is_isotropic(a, b, c));
                if c_disjoint && swap_ok {
                    iso_via_swap_count += 1;
                }

                // 4. Presentation-observation reciprocity holds on all PSD forms (even B != 0):
                for u in [(1i64, 0), (0, 1), (1, 1), (1, -1), (2, -1)] {
                    for v in [(1i64, 0), (0, 1), (1, 1), (-1, 2), (1, -3)] {
                        let bil = q_bilin(a, b, c, u, v);
                        let ind_uv = probe_indep_on_box(a, b, c, u, v, 60);
                        let ind_vu = probe_indep_on_box(a, b, c, v, u, 60);
                        assert_eq!(ind_uv, bil == zero);
                        assert_eq!(ind_vu, bil == zero);
                    }
                }
            }
        }
    }

    assert_eq!(psd_count, 255);
    assert_eq!(split_count, 49);
    assert_eq!(iso_via_swap_count, 7);
}

#[test]
fn q_star_upstream_countermodel_and_der11040_incompatibility() {
    let two = Ratio::from_integer(2);
    // q_*(m, n) = 3 m^2 + 2 m n + n^2 satisfies outer Mix(2), Swap, Par, AddAxes, inner Mix1, Par1, Reciprocal:
    for a1 in -2..=2i64 {
        for a2 in -2..=2i64 {
            for b1 in -2..=2i64 {
                for b2 in -2..=2i64 {
                    let s = ((a1, a2), (b1, b2));
                    let ms = mix_real(s);
                    let r_s = q_star(s.0) + q_star(s.1);
                    let r_ms = q_star(ms.0) + q_star(ms.1);
                    assert_eq!(r_ms, two * r_s);
                    assert_eq!(q_star(m_op(s.0)), two * q_star(s.0));
                    assert_eq!(
                        q_star(add_pair(s.0, s.1)) + q_star(sub_pair(s.0, s.1)),
                        two * q_star(s.0) + two * q_star(s.1)
                    );
                }
            }
        }
    }
    // Both probe-independence directions fail at ((1,0),(0,1)) and unit split fails:
    assert!(q_star((1, -1)) < q_star((1, 0)));
    assert!(q_star((-1, 2)) < Ratio::from_integer(4) * q_star((0, 1)));
    assert_ne!(q_star((1, 1)), q_star((1, 0)) + q_star((0, 1)));

    // InnerSwap alone allows nonsquare q_+(m, n) = (m + n)^2:
    let one = Ratio::from_integer(1);
    assert!(is_psd_triple(one, one, one));
    assert!(inner_swap_on_box(one, one, one, 3));
    assert_ne!(
        q_form(one, one, one, (1, 1)),
        q_form(one, one, one, (1, 0)) + q_form(one, one, one, (0, 1))
    );

    // DER-11040 weighted L1 gauges w0 |m| + w1 |n| have no positive outer-mixing scale unless w0 = w1 = 0:
    for w0 in 0..=4i128 {
        for w1 in 0..=4i128 {
            if w0 == 0 && w1 == 0 {
                continue;
            }
            let l1_q = |z: (i64, i64)| -> Q {
                Ratio::from_integer(w0 * (z.0.abs() as i128) + w1 * (z.1.abs() as i128))
            };
            let r_read = |s: ((i64, i64), (i64, i64))| -> Q { l1_q(s.0) + l1_q(s.1) };
            // If w0 > 0, ((1,0),(0,0)) requires c = 2 while ((1,0),(1,0)) requires c = 1; analogously for w1 > 0:
            if w0 > 0 {
                let c_from_single = r_read(mix_real(((1, 0), (0, 0)))) / r_read(((1, 0), (0, 0)));
                let c_from_pair = r_read(mix_real(((1, 0), (1, 0)))) / r_read(((1, 0), (1, 0)));
                assert_eq!(c_from_single, Ratio::from_integer(2));
                assert_eq!(c_from_pair, Ratio::from_integer(1));
            }
            if w1 > 0 {
                let c_from_single = r_read(mix_real(((0, 1), (0, 0)))) / r_read(((0, 1), (0, 0)));
                let c_from_pair = r_read(mix_real(((0, 1), (0, 1)))) / r_read(((0, 1), (0, 1)));
                assert_eq!(c_from_single, Ratio::from_integer(2));
                assert_eq!(c_from_pair, Ratio::from_integer(1));
            }
        }
    }
}

#[test]
fn phase_coupled_mixing_selects_isotropic_and_distinguishes_orientation() {
    let two = Ratio::from_integer(2);
    for ka in 0..=4i128 {
        for kb in -4..=4i128 {
            for kc in 0..=4i128 {
                let a = Ratio::new(ka, 2);
                let b = Ratio::new(kb, 2);
                let c = Ratio::new(kc, 2);
                if !is_psd_triple(a, b, c) {
                    continue;
                }
                let mut keeps_phase_pos = true;
                for s in [
                    ((0i64, 0), (1, 0)),
                    ((0, 0), (1, 1)),
                    ((1, 0), (0, 1)),
                    ((2, -1), (1, 3)),
                ] {
                    let mp = mix_phase_pos(s);
                    if q_form(a, b, c, mp.0) + q_form(a, b, c, mp.1)
                        != two * (q_form(a, b, c, s.0) + q_form(a, b, c, s.1))
                    {
                        keeps_phase_pos = false;
                        break;
                    }
                }
                assert_eq!(keeps_phase_pos, is_isotropic(a, b, c));
            }
        }
    }

    let s0 = ((1i64, 0), (0, 1));
    let mr = mix_real(s0);
    let mp = mix_phase_pos(s0);
    let mn = mix_phase_neg(s0);
    assert_eq!((norm_sq_pair(mr.0), norm_sq_pair(mr.1)), (2, 2));
    assert_eq!((norm_sq_pair(mp.0), norm_sq_pair(mp.1)), (0, 4));
    assert_eq!((norm_sq_pair(mn.0), norm_sq_pair(mn.1)), (4, 0));
}

#[test]
fn archimedean_escape_witness_refuses_i64_overflow_instead_of_wrapping() {
    assert_eq!(
        archimedean_escape_witness(Ratio::from_integer(0), Ratio::from_integer(5)),
        None
    );
    // Product (|gn| + 1) * bd = (10^7 + 1) * 10^12 = 10^19 + 10^12 > i64::MAX must return None,
    // never wrapping to a non-positive false witness in --release.
    assert_eq!(
        archimedean_escape_witness(
            Ratio::new(1, 1_000_000_000_000i128),
            Ratio::new(10_000_000i128, 1)
        ),
        None
    );
    // Denominator exceeding i64::MAX and numerator at i128::MIN must both refuse cleanly.
    assert_eq!(
        archimedean_escape_witness(
            Ratio::new(1, (i64::MAX as i128) + 1),
            Ratio::from_integer(0)
        ),
        None
    );
    assert_eq!(
        archimedean_escape_witness(Ratio::from_integer(-1), Ratio::from_integer(i128::MIN)),
        None
    );
    // Exact boundary witness r == i64::MAX (|gn| + 1 == i64::MAX, bd == 1) succeeds and satisfies escape.
    let beta = Ratio::from_integer(1);
    let gamma = Ratio::from_integer((i64::MAX as i128) - 1);
    let (p, r) = archimedean_escape_witness(beta, gamma).expect("fits at i64::MAX");
    assert_eq!((p, r), (-1, i64::MAX));
    let lhs = Ratio::from_integer(2)
        * Ratio::from_integer(r as i128)
        * Ratio::from_integer(p as i128)
        * beta
        + Ratio::from_integer((p * p) as i128) * gamma;
    assert!(lhs < Ratio::from_integer(0));
}

#[test]
fn large_rationals_and_negative_bounds_do_not_wrap_in_operational_splitting() {
    let max_q = Ratio::from_integer(i128::MAX);
    let one = Ratio::from_integer(1);
    let zero = Ratio::from_integer(0);

    // Negative bounds (including i64::MIN) denote empty boxes and never wrap -bound:
    assert!(probe_indep_on_box(one, one, one, (1, 0), (0, 1), 0));
    assert!(probe_indep_on_box(one, one, one, (1, 0), (0, 1), i64::MIN));
    assert!(slot_sign_flip_on_box(one, one, one, -1));
    assert!(slot_sign_flip_on_box(one, one, one, i64::MIN));
    assert!(inner_swap_on_box(one, zero, zero, -1));
    assert!(inner_swap_on_box(one, zero, zero, i64::MIN));

    // polar_pair_qform cancels A u^2 + C v^2 even when q(u + v) alone exceeds i128::MAX:
    assert_eq!(
        polar_pair_qform(max_q, one, max_q, (1, 0), (0, 1)),
        Ratio::from_integer(4)
    );
    // q_bilin cancels intermediate products that exceed i128::MAX:
    assert_eq!(q_bilin(max_q, zero, -max_q, (2, 2), (1, 1)), zero);

    // Cold-path probe_indep_on_box with large Q coefficients does not wrap rr * qu negative:
    assert!(probe_indep_on_box(max_q, zero, max_q, (1, 0), (0, 1), 4));
    assert!(!probe_indep_on_box(max_q, one, one, (1, 0), (0, 1), 4));

    // Genuine output overflow in q_bilin / polar_pair_qform panics with out-of-range message:
    let err = std::panic::catch_unwind(|| q_bilin(max_q, zero, zero, (2, 0), (1, 0)))
        .expect_err("expected overflow panic");
    let msg = err
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| err.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("");
    assert!(msg.contains("operational_inner_splitting: exact value out of the i64/i128 range"));
}
