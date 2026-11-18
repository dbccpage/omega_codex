//! Checks for `DER-12306` (`WitnessedDifference.GaussianReadout`):
//! 1. `M`-image parity, ray decomposition `s = M^n(p)`, 2-adic valuation `v_2(s)`,
//!    closed-form depth `n(s) = v_2(s) + v_2(M s)`, and `D_4` root-class sizes `4` vs `8`.
//! 2. Lattice polarization and 4-step rational Lagrange square peeling on `Z[i]^2`.
//! 3. Bounded `testComponentBool` search (`n <= l1_bound(s)`) and the two weakened-axis
//!    counterexamples `exReIm` and `exReal`.

use num_rational::Ratio;
use num_traits::Zero;
use omega_codex_kernels::spine::information::gaussian_readout::*;

#[test]
fn orbit_ray_decomposition_and_depth_sum_on_box() {
    let states = state_box(3);
    assert_eq!(states.len(), 7usize.pow(4));

    for &s in &states {
        let in_image = states.iter().any(|&t| mix(t) == s);
        if s.0 .0.abs() <= 2 && s.0 .1.abs() <= 2 && s.1 .0.abs() <= 2 && s.1 .1.abs() <= 2 {
            assert_eq!(in_image, eq_mod2(s.0, s.1));
        }
        if eq_mod2(s.0, s.1) {
            let t = unmix(s).expect("eq_mod2 implies unmix succeeds");
            assert_eq!(mix(t), s);
        } else {
            assert_eq!(unmix(s), None);
        }

        if s == ZERO_STATE {
            assert_eq!(ray_decomp(s), None);
            assert_eq!(v_two(s), None);
            continue;
        }

        let (n, p) = ray_decomp(s).expect("nonzero state decomposes");
        assert!(is_root(p));
        assert_eq!(iter_mix(n, p), s);

        let k = v_two(s).expect("nonzero state has finite v_2");
        let j = v_two(mix(s)).expect("M(s) is nonzero and has finite v_2");
        assert_eq!(n, k + j, "depth_sum n(s) = v_2(s) + v_2(M s) failed at {s:?}");

        let cls = signed_perm_orbit(p);
        if p.0 == ZERO_GI || p.1 == ZERO_GI {
            assert_eq!(cls.len(), 4);
        } else {
            assert_eq!(cls.len(), 8);
        }
    }
}

#[test]
fn polarization_lagrange_squares_and_separable_axis_sum() {
    let d0 = Ratio::new(3i128, 2);
    let e0 = Ratio::new(-1i128, 1);
    let f0 = Ratio::new(2i128, 1);
    let readout = |s: State| axis_sum(d0, e0, f0, s);

    let a = polarize_mat4(&readout);
    for i in 0..4 {
        for j in 0..4 {
            assert_eq!(a[i][j], a[j][i]);
        }
    }

    let (weights, rows) = lagrange_peel4(a);
    for w in weights {
        assert!(w >= Q::zero());
    }

    let box2 = state_box(2);
    let two = Ratio::from_integer(2);
    for &s in &box2 {
        let val = readout(s);
        assert!(val >= Q::zero());
        assert_eq!(eval_mat4(&a, s), val);

        let v = [
            Ratio::from_integer(s.0 .0 as i128),
            Ratio::from_integer(s.0 .1 as i128),
            Ratio::from_integer(s.1 .0 as i128),
            Ratio::from_integer(s.1 .1 as i128),
        ];
        let mut peeled = Q::zero();
        for k in 0..4 {
            let mut lin = Q::zero();
            for j in 0..4 {
                lin += rows[k][j] * v[j];
            }
            peeled += weights[k] * lin * lin;
        }
        assert_eq!(peeled, val);
        assert_eq!(readout(mix(s)), two * val);
        assert_eq!(readout(swap(s)), val);
        assert_eq!(readout(s), readout((s.0, ZERO_GI)) + readout((ZERO_GI, s.1)));
    }
}

#[test]
fn bounded_cut_norm_and_weak_axis_counterexamples() {
    let roots = signed_perm_orbit(TEST_PAIR);
    assert_eq!(roots.len(), 8);
    for n in 0..=8 {
        for &p in &roots {
            let s = iter_mix(n, p);
            assert!(n <= l1_bound(s));
            assert!(test_component_bool(s));
        }
    }

    let box2 = state_box(2);
    let two = Ratio::from_integer(2);
    for &s in &box2 {
        assert_eq!(ex_re_im(mix(s)), two * ex_re_im(s));
        assert_eq!(ex_re_im(swap(s)), ex_re_im(s));
        assert_eq!(ex_real_axes(mix(s)), two * ex_real_axes(s));
        assert_eq!(ex_real_axes(swap(s)), ex_real_axes(s));
    }

    for x in -4..=4 {
        for y in -4..=4 {
            assert_eq!(
                ex_re_im(((x, y), ZERO_GI)),
                ex_re_im(((x, 0), ZERO_GI)) + ex_re_im(((0, y), ZERO_GI))
            );
            assert_eq!(
                ex_re_im((ZERO_GI, (x, y))),
                ex_re_im((ZERO_GI, (x, 0))) + ex_re_im((ZERO_GI, (0, y)))
            );
            assert_eq!(
                ex_real_axes(((x, 0), (y, 0))),
                ex_real_axes(((x, 0), ZERO_GI)) + ex_real_axes((ZERO_GI, (y, 0)))
            );
        }
    }

    assert_eq!(ex_re_im(TEST_PAIR), Q::zero());
    assert_eq!(
        ex_re_im(((1, 0), ZERO_GI)) + ex_re_im((ZERO_GI, (0, 1))),
        Ratio::from_integer(2)
    );
    assert_eq!(ex_real_axes(TEST_PAIR), Q::zero());
    assert_eq!(
        ex_real_axes(((1, 0), ZERO_GI)) + ex_real_axes((ZERO_GI, (0, 1))),
        Ratio::from_integer(1)
    );
}

#[test]
fn i64_boundary_unmix_ray_decomp_and_test_component() {
    assert!(eq_mod2((i64::MAX, 0), (-1, 0)));
    assert!(eq_mod2((i64::MIN, i64::MAX), (0, -1)));
    assert_eq!(
        unmix(((i64::MAX, 0), (i64::MAX, 0))),
        Some(((i64::MAX, 0), ZERO_GI))
    );
    assert_eq!(
        unmix(((i64::MAX, 0), (i64::MIN + 1, 0))),
        Some((ZERO_GI, (i64::MAX, 0)))
    );

    // M^126((-1, 0), (0, -1)) == ((i64::MIN, 0), (0, i64::MIN)) is in testComponent at depth 126.
    let deep = ((i64::MIN, 0), (0, i64::MIN));
    assert_eq!(ray_decomp(deep), Some((126, ((-1, 0), (0, -1)))));
    assert_eq!(v_two(deep), Some(63));
    assert!(test_component_bool(deep));
    assert_eq!(ex_re_im(deep), Q::zero());

    // Large non-member coordinates finish in bounded steps without overflowing iter_mix or u64 L1 sum.
    let non_member = ((i64::MIN, i64::MIN), (i64::MIN, i64::MAX));
    assert!(!test_component_bool(non_member));
    assert!(!test_component_bool(((0, 0), (0, 200))));
}
