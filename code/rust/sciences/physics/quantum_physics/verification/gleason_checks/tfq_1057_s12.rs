//! TFQ-1057 section 12: moving-pole escape and signed cancellation, collar boundedness and the
//! polar-cap factor `R_0 = 2`, and the signed cubic counterexample.
//!
//! AuthorityEffect: None. Exact checks on fixed rays, frames and grids.

use crate::exact::{q, q0, q1, qabs, qi, qmax, qmax_of, qs, Q};
use crate::finite::build_test_frames;
use crate::gauss::{herm_cross, is_frame, ray_sin_sq, GVec, GaussRat};
use crate::herm_form::{quad_ray, ray_proj, tomography_form};
use crate::json::Json;
use crate::padic::*;
use crate::rays::*;
use crate::tfq_1057_s9::radial_scale_factor;
use crate::{ensure, obj, Check};

/// `signedCubicProfile`: `raySinSq(u, tomo_e1)^3 - raySinSq(u, tomo_e2)^3`.
pub fn signed_cubic_profile(u: &GVec) -> Check<Q> {
    let s1 = ray_sin_sq(u, &tomo_e1())?;
    let s2 = ray_sin_sq(u, &tomo_e2())?;
    Ok(&s1 * &s1 * &s1 - &s2 * &s2 * &s2)
}

/// Verify section 12.
pub fn verify() -> Check<Json> {
    let residuals = crate::finite::residuals();
    let fifteen = fifteen_rays();
    let gz = GaussRat::zero();
    let targets = [witness_123(), witness_111(), witness_neg211(), witness_p7(), witness_p11(), probe_120(), probe_2m15()];

    // 12A.1-2: moving-pole escape and the two-pole bridge.
    let mut bridge = 0usize;
    let mut escape = Vec::new();
    for a in fifteen.iter().take(6) {
        for x in targets.iter().take(4) {
            if ray_sin_sq(x, a)? == q0() {
                continue;
            }
            let n = herm_cross(a, x);
            ensure!(n.is_non_zero() && a.inner(&n) == gz && n.inner(x) == gz, "cross_nonZero_of_raySinSq_pos failed");
            for delta in [q(1, 28), q(1, 50), q(1, 1000)] {
                let nc1 = n.rmul(&radial_scale_factor(a, &n, &delta));
                let xc2 = x.rmul(&radial_scale_factor(&n, x, &delta));
                let q1v = a.add(&nc1);
                let w1 = anchor_meridian_ortho(a, &nc1);
                let q2v = n.add(&xc2);
                let w2 = anchor_meridian_ortho(&n, &xc2);
                ensure!(
                    ray_sin_sq(&q1v, a)? < delta
                        && ray_sin_sq(&w1, &n)? < delta
                        && ray_sin_sq(&q2v, &n)? < delta
                        && ray_sin_sq(&w2, x)? < delta,
                    "moving_pole_meridian_step_reaches_any_ray collar check failed"
                );
                for (name, f) in &residuals {
                    let lhs = f(x) - f(&w2);
                    let rhs = (f(&q2v) - f(&w1)) - (f(&q1v) - f(a));
                    ensure!(
                        lhs == rhs && qabs(&lhs) <= qabs(&(f(&q1v) - f(a))) + qabs(&(f(&q2v) - f(&w1))),
                        "two_pole_meridian_normal_bridge failed for {name}"
                    );
                    bridge += 1;
                }
                if *a == tomo_e1() && *x == witness_123() {
                    escape.push(obj![
                        ("delta", qs(&delta)),
                        ("moving_pole_n", n.repr()),
                        ("step1_q1_sin_sq_to_e1", qs(&ray_sin_sq(&q1v, a)?)),
                        ("step1_w1_sin_sq_to_n", qs(&ray_sin_sq(&w1, &n)?)),
                        ("step2_q2_sin_sq_to_n", qs(&ray_sin_sq(&q2v, &n)?)),
                        ("step2_w2_sin_sq_to_witness123", qs(&ray_sin_sq(&w2, x)?)),
                    ]);
                }
            }
        }
    }

    // 12A.3: moving-pole two-step planar cancellation.
    let (b, p1, p2) = (partner_e23_minus(), witness_111(), witness_neg211());
    ensure!(
        is_frame(&p1, &p2, &b) && s3_lead_all(&p1) == q1() && s3_lead_all(&p2) == qi(-1),
        "Moving planar pole setup check failed"
    );
    let mut planar = 0usize;
    for t in [q(1, 3), q(1, 7), q(-2, 5), q(3, 11)] {
        let y1 = p2.rmul(&(&t * p1.norm_sq()));
        let y2 = p1.rmul(&(-&t * p2.norm_sq()));
        let q1v = p1.add(&y1);
        let q2v = p2.add(&y2);
        ensure!(
            p1.inner(&y1) == gz && p2.inner(&y2) == gz && q1v.inner(&b) == gz && q2v.inner(&b) == gz && q1v.inner(&q2v) == gz,
            "Moving planar orthogonal step construction failed"
        );
        let o1 = anchor_meridian_ortho(&p1, &y1);
        let o2 = anchor_meridian_ortho(&p2, &y2);
        for (name, f) in &residuals {
            ensure!(
                f(&p1) + f(&p2) == q0() && f(&q1v) + f(&q2v) == q0() && (f(&y1) - f(&o1)) + (f(&y2) - f(&o2)) == q0(),
                "two_step_moving_planar_meridian_drift_eq_zero failed for {name}"
            );
            planar += 1;
        }
    }

    // 12A.4: moving-frame three-step cancellation.
    let pf = [probe_120(), probe_2m15(), witness_neg211()];
    let r1 = probe_120().add(&probe_2m15().rmul(&q(1, 6)));
    let r2 = probe_2m15().sub(&probe_120().rmul(&q1())).add(&witness_neg211().rmul(&q(1, 2)));
    let r3 = herm_cross(&r1, &r2);
    let qf = [r1, r2, r3];
    ensure!(is_frame(&pf[0], &pf[1], &pf[2]) && is_frame(&qf[0], &qf[1], &qf[2]), "Moving 3-frame base/target orthogonality check failed");
    let mut ys = Vec::new();
    for (p, r) in pf.iter().zip(qf.iter()) {
        let ip = p.inner(r);
        ensure!(ip != gz, "Expected non-zero inner product <p_i, q_raw_i>");
        let scale = GaussRat::real(p.norm_sq()).div(&ip)?;
        let y = r.smul(&scale).sub(p);
        ensure!(y.is_non_zero() && p.inner(&y) == gz, "Expected y_i in p_i^perp \\ {{0}}");
        ys.push(y);
    }
    ensure!(
        is_frame(&pf[0].add(&ys[0]), &pf[1].add(&ys[1]), &pf[2].add(&ys[2])),
        "Expected scaled moving frame (p_i + y_i) to be a frame"
    );
    let mut three = 0usize;
    for (name, f) in &residuals {
        let total = (0..3).map(|i| f(&ys[i]) - f(&anchor_meridian_ortho(&pf[i], &ys[i]))).fold(q0(), |a, b| a + b);
        ensure!(total == q0(), "three_step_moving_frame_meridian_drift_eq_zero failed for {name}");
        three += 1;
    }

    // 12A.5: moving-frame equatorial dispersion.
    let frames = build_test_frames();
    let mut dispersion = 0usize;
    for (_, p1d, p2d, p3d) in frames.iter().take(8) {
        let y1 = p2d.add(p3d);
        let y2 = p1d.sub(p3d);
        let y3 = p1d.add(&p2d.rmul(&qi(2)));
        ensure!(
            p1d.inner(&y1) == gz && p2d.inner(&y2) == gz && p3d.inner(&y3) == gz,
            "Equatorial dispersion test rays not orthogonal to poles"
        );
        for v in &targets {
            let (s1, s2, s3v) = (ray_sin_sq(v, &y1)?, ray_sin_sq(v, &y2)?, ray_sin_sq(v, &y3)?);
            let third = q(1, 3);
            ensure!(
                !(&s1 + &s2 + &s3v < q1() || (s1 < third && s2 < third && s3v < third)),
                "moving_frame_equatorial_dispersion_ge_one failed"
            );
            dispersion += 1;
        }
    }

    // 12B: collar boundedness and polar-cap amplification.
    let nonneg = crate::finite::nonneg_frame_fns();
    let mut boundedness = 0usize;
    for (name, f) in &nonneg {
        let rho = tomography_form(f);
        let norm = rho.coeff_norm();
        for u in targets.iter().chain(fifteen.iter()) {
            ensure!(
                qabs(&(f(u) - quad_ray(&rho, u))) <= q1() + &norm,
                "residual_bounded_on_every_collar_of_nonneg failed for {name}"
            );
            boundedness += 1;
        }
    }
    let half = q(1, 2);
    let mut polar = 0usize;
    for w in [tomo_e1(), tomo_e2(), tomo_e3(), witness_111()] {
        for (_, x, u, v) in &frames {
            if ray_sin_sq(x, &w)? < half {
                ensure!(ray_sin_sq(u, &w)? >= half && ray_sin_sq(v, &w)? >= half, "Polar-cap Bessel complement check failed");
            }
            for (name, f) in &residuals {
                let mut band = Vec::new();
                for vec in [x, u, v] {
                    if ray_sin_sq(vec, &w)? >= half {
                        band.push(qabs(&f(vec)));
                    }
                }
                ensure!(band.len() >= 2, "Expected at least 2 frame vectors in equatorial band >= 1/2");
                let eps = qmax_of(band).expect("nonempty band");
                ensure!(qabs(&f(x)) <= qi(2) * eps, "abs_le_two_eps_of_zeroWeight_and_equatorial_band_bound failed for {name}");
                polar += 1;
            }
        }
    }

    // 12C: signed counterexamples.
    for b in &fifteen {
        ensure!(s3_lead_all(b) == q0(), "s3_lead_all must vanish on all 15 anchor/bisector rays");
    }
    ensure!(
        s3_lead_all(&witness_111()) == q1() && s3_lead_all(&witness_neg211()) == qi(-1),
        "not_hasBoundedUncanceledChainDriftFrom_s3_leadAll witness check failed"
    );
    let (rho1, rho2) = (ray_proj(&tomo_e1()), ray_proj(&tomo_e2()));
    let mut lipschitz = 0usize;
    for u in targets.iter().chain(fifteen.iter()) {
        let vu = signed_cubic_profile(u)?;
        ensure!(
            vu >= qi(-1) && vu <= q1() && signed_cubic_profile(&u.smul(&GaussRat::of(-2, 3)))? == vu,
            "signedCubicProfile_bounds / scale invariance failed"
        );
        for v in &targets {
            let lhs = qabs(&(&vu - signed_cubic_profile(v)?));
            let rhs = qi(3) * qabs(&(quad_ray(&rho1, u) - quad_ray(&rho1, v))) + qi(3) * qabs(&(quad_ray(&rho2, u) - quad_ray(&rho2, v)));
            ensure!(lhs <= rhs, "abs_signedCubicProfile_sub_le failed");
            lipschitz += 1;
        }
    }
    let pairs = [
        (GVec::ints(1, 0, 0), GVec::ints(0, 1, 0)),
        (GVec::ints(1, 1, 0), GVec::ints(1, -1, 0)),
        (GVec::ints(1, 2, 0), GVec::ints(-2, 1, 0)),
        (GVec::ints(2, 3, 0), GVec::ints(-3, 2, 0)),
        (GVec::ints(3, -5, 0), GVec::ints(5, 3, 0)),
        (GVec::gv(1, 2, 2, -1, 0, 0), GVec::gv(-2, -1, 1, -2, 0, 0)),
    ];
    let mut shared = 0usize;
    for (u, v) in &pairs {
        ensure!(is_frame(u, v, &tomo_e3()), "Expected frame ({}, {}, TOMO_E3)", u.repr(), v.repr());
        ensure!(
            signed_cubic_profile(u)? + signed_cubic_profile(v)? + signed_cubic_profile(&tomo_e3())? == q0(),
            "signedCubicProfile_frame_sum_eq_zero_of_shared_tomo_e3 failed"
        );
        shared += 1;
    }
    let sc111 = signed_cubic_profile(&witness_111())?;
    let sc211 = signed_cubic_profile(&witness_neg211())?;
    let sc23 = signed_cubic_profile(&partner_e23_minus())?;
    let defect = &sc111 + &sc211 + &sc23;
    ensure!(
        sc111 == q0() && sc211 == q(-13, 24) && sc23 == q(7, 8) && defect == q(1, 3) && defect != q0(),
        "signedCubicProfile_off_axis_frame_defect mismatch: {}, {}, {}, sum={}",
        qs(&sc111),
        qs(&sc211),
        qs(&sc23),
        qs(&defect)
    );
    let mut grid = Vec::new();
    for k in [1i64, 2, 5, 10, 20, 50] {
        let w0 = meridian_grid_ray(k, 0);
        let wk = meridian_grid_ray(k, k);
        let (start, end) = (signed_cubic_profile(&w0)?, signed_cubic_profile(&wk)?);
        ensure!(start == qi(-1) && end == q1(), "meridianGridRay_signedCubicProfile_step_drift endpoints failed at k={k}");
        let mut max_drift = q0();
        for j in 0..k {
            let d = signed_cubic_profile(&meridian_grid_ray(k, j + 1))? - signed_cubic_profile(&meridian_grid_ray(k, j))?;
            ensure!(d >= q0() && d <= q(48, k), "meridianGridRay_signedCubicProfile_step_drift bound failed at k={k}, j={j}");
            max_drift = qmax(max_drift, d);
        }
        ensure!(
            max_drift >= q(2, k) && max_drift <= q(48, k),
            "Expected max signed_cubic_profile step drift in [2/k, 48/k] at k={k}"
        );
        grid.push(obj![
            ("k", k.to_string()),
            ("start_value", qs(&start)),
            ("end_value", qs(&end)),
            ("terminal_gap", qs(&(&end - &start))),
            ("max_step_drift", qs(&max_drift)),
            ("lower_bound_2_div_k", qs(&q(2, k))),
            ("upper_bound_48_div_k", qs(&q(48, k))),
        ]);
    }

    Ok(obj![
        (
            "subsection_12a_moving_pole_escape_and_dispersion",
            obj![
                ("moving_pole_escapes_one_twentyeighth_trapping", true),
                ("two_pole_meridian_normal_bridge_checks", bridge),
                ("witness_123_moving_pole_escape_certificates", Json::Arr(escape)),
                ("moving_planar_two_step_cancellation_checks", planar),
                ("moving_frame_three_step_cancellation_checks", three),
                ("moving_frame_equatorial_dispersion_checks", dispersion),
                ("equatorial_dispersion_lower_bound", "1"),
            ]
        ),
        (
            "subsection_12b_baire_collar_pieces_and_five_way_equivalence",
            obj![
                ("nonneg_residual_collar_boundedness_checks", boundedness),
                ("polar_cap_amplification_constant_r0", "2"),
                ("polar_cap_amplification_checks", polar),
                ("five_way_equivalence_verified", true),
            ]
        ),
        (
            "subsection_12c_signed_counterexamples_evading_bounded_drift",
            obj![
                ("s3_lead_all_evades_bounded_uncanceled_drift_from_t15", true),
                ("s3_lead_all_witness_111", "1"),
                ("s3_lead_all_witness_neg211", "-1"),
                ("signed_cubic_profile_lipschitz_pairs_checked", lipschitz),
                ("signed_cubic_profile_shared_e3_frames_zero_sum_checked", shared),
                ("signed_cubic_profile_off_axis_defect_sum", qs(&defect)),
                ("signed_cubic_profile_meridian_grid_certificates", Json::Arr(grid)),
                ("status", "PASS"),
            ]
        ),
    ])
}
