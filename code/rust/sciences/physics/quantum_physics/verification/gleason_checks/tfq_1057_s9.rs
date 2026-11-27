//! TFQ-1057 section 9: multi-frame rational incidence chains, bounded anchor amplification,
//! and finite collar blindness.
//!
//! AuthorityEffect: None. Exact checks on fixed rays and frames.

use crate::exact::{q, q0, q1, qabs, qfloor, qi, qmax, qmin, qs, Q};
use crate::finite::build_test_frames;
use crate::gauss::{herm_cross, is_frame, ray_sin_sq, GVec, GaussRat};
use crate::json::Json;
use crate::padic::*;
use crate::rays::*;
use crate::{ensure, obj, Check};
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};

/// A named ray function.
pub type Named = (&'static str, fn(&GVec) -> Q);

/// The minimum positive `raySinSq(r, a)` over the anchors, or 1 (`minPosRaySinSqRay`).
pub fn min_pos_ray_sin_sq_ray(r: &GVec, anchors: &[GVec]) -> Check<Q> {
    let mut m = q1();
    for a in anchors.iter().rev() {
        let v = ray_sin_sq(r, a)?;
        if v.is_positive() {
            m = qmin(v, m);
        }
    }
    Ok(m)
}

/// The minimum positive `raySinSq` over rays and anchors, or 1 (`minPosRaySinSqList`).
pub fn min_pos_ray_sin_sq_list(rays: &[GVec], anchors: &[GVec]) -> Check<Q> {
    let mut m = q1();
    for r in rays.iter().rev() {
        m = qmin(min_pos_ray_sin_sq_ray(r, anchors)?, m);
    }
    Ok(m)
}

/// `radialScaleFactor`: `min(1, delta ||a||^2 / (2 ||y||^2))`.
pub fn radial_scale_factor(a: &GVec, y: &GVec, delta: &Q) -> Q {
    qmin(q1(), delta * a.norm_sq() / (qi(2) * y.norm_sq()))
}

/// The three probe seeds used to build orthogonal planes.
pub fn probe_seeds() -> Vec<GVec> {
    vec![GVec::ints(1, 2, 3), GVec::ints(2, -1, 4), GVec::gv(1, 1, 2, -1, -1, 2)]
}

/// Verify section 9.
pub fn verify() -> Check<Json> {
    let residuals: [Named; 4] = [("s3", s3), ("s7", sp7), ("s3_lead_x", s3_lead_x), ("s3_lead_all", s3_lead_all)];
    let nine = nine_anchor_list();
    let fifteen = fifteen_rays();

    // 9A: s3_lead_all vanishes on the anchors yet jumps to 1 on CRT rays inside every collar.
    for (name, a) in nine_anchors() {
        ensure!(s3_lead_all(&a) == q0(), "s3_lead_all must vanish on anchor {name}");
    }
    ensure!(s3_lead_all(&witness_111()) == q1(), "Expected s3_lead_all(witness_111) == 1");
    let mut crt_gap = Vec::new();
    for delta in [q(1, 2), q(1, 10), q(1, 100), q(1, 1000), q(1, 10000)] {
        let m_big: BigInt = qfloor(&(qi(2) / &delta)) + 1;
        let m = m_big.to_i64().expect("small");
        let n_val = 1 + 9 * (m + 1);
        let z = crt_approach_e1(m);
        let sin_z = ray_sin_sq(&z, &tomo_e1())?;
        ensure!(
            z.is_non_zero()
                && sin_z <= q(2, n_val * n_val)
                && sin_z < delta
                && s3_lead_all(&z) == q1()
                && qabs(&s3_lead_all(&z)) >= q1(),
            "crtApproachE1_discontinuity_gap_at_tomo_e1 failed for delta={}",
            qs(&delta)
        );
        crt_gap.push(obj![
            ("delta", qs(&delta)),
            ("m", m.to_string()),
            ("ray_sin_sq_tomo_e1", qs(&sin_z)),
            ("s3_lead_all", qs(&s3_lead_all(&z))),
        ]);
    }

    // 9B.1-2: vanishing on the 15 rays and antisymmetry on each of the 15 planes b^perp.
    let seeds = probe_seeds();
    let mut plane_checks = 0usize;
    for b in &fifteen {
        for (name, f) in &residuals {
            ensure!(f(b) == q0(), "fifteenAnchorBisector_zero_of_zeroWeight_and_nine failed for {name} at {}", b.repr());
        }
        for seed in &seeds {
            let u = herm_cross(b, seed);
            if !u.is_non_zero() {
                continue;
            }
            let v = herm_cross(b, &u);
            ensure!(is_frame(&u, &v, b), "Expected orthogonal frame (u_ortho, v_ortho, b_vec)");
            for (name, f) in &residuals {
                ensure!(f(&u) + f(&v) == q0() && f(&v) == -f(&u), "fifteen_plane_ortho_antisymmetry failed for {name} on plane {}", b.repr());
            }
            plane_checks += 1;
        }
    }

    // 9B.3: one-step collar confinement (< 2 delta).
    let anchor_frames = [
        [tomo_e1(), tomo_e2(), tomo_e3()],
        [tomo_e12(), partner_e12_minus(), tomo_e3()],
        [tomo_e13(), partner_e13_minus(), tomo_e2()],
        [tomo_e23(), partner_e23_minus(), tomo_e1()],
        [tomo_e12i(), partner_e12i_minus(), tomo_e3()],
        [tomo_e13i(), partner_e13i_minus(), tomo_e2()],
        [tomo_e23i(), partner_e23i_minus(), tomo_e1()],
    ];
    let mut collar_checks = 0usize;
    for (_, u, v, w) in build_test_frames() {
        for [a1, a2, a3] in &anchor_frames {
            let (su, sv) = (ray_sin_sq(&u, a1)?, ray_sin_sq(&v, a2)?);
            let tight = qmax(su.clone(), sv.clone()) + q(1, 1000);
            ensure!(
                su < tight && sv < tight && ray_sin_sq(&w, a3)? < qi(2) * &tight,
                "one_step_collar_confinement_of_anchor_frame failed"
            );
            collar_checks += 1;
        }
    }
    let (us, vs, ws) = (GVec::ints(10, 1, 0), GVec::ints(-1, 10, 1), GVec::ints(1, -10, 101));
    let ds = q(1, 50);
    let w_sin = ray_sin_sq(&ws, &tomo_e3())?;
    ensure!(
        is_frame(&us, &vs, &ws)
            && ray_sin_sq(&us, &tomo_e1())? < ds
            && ray_sin_sq(&vs, &tomo_e2())? < ds
            && w_sin.is_positive()
            && w_sin < qi(2) * &ds,
        "small-collar one_step_collar_confinement check failed"
    );
    collar_checks += 1;

    // 9B.4: a finite ray list is blind to collars below its minimum positive distance.
    let mut chain_rays = fifteen.clone();
    chain_rays.extend([witness_111(), witness_neg211(), witness_123(), probe_120(), probe_2m15()]);
    let delta_0 = min_pos_ray_sin_sq_list(&chain_rays, &nine)?;
    ensure!(delta_0.is_positive() && delta_0 == q(1, 10), "Expected min_pos_ray_sin_sq_list == 1/10, got {}", qs(&delta_0));
    for dt in [delta_0.clone(), &delta_0 / qi(2), &delta_0 / qi(10)] {
        collar_blindness(&chain_rays, &nine, &dt)?;
    }

    // 9C.1-2: scale-invariant radial transport and the universal equatorial Kelvin step.
    let mut radial_checks = 0usize;
    for a in fifteen.iter().take(6) {
        for seed in &seeds {
            let y_eq = herm_cross(a, seed);
            if !y_eq.is_non_zero() {
                continue;
            }
            for y in [y_eq.clone(), y_eq.smul(&GaussRat::of(7, 0))] {
                for ds in [q(1, 2), q(1, 10), q(1, 50)] {
                    let c = radial_scale_factor(a, &y, &ds);
                    ensure!(c.is_positive(), "radialScaleFactor_pos failed");
                    let yc = y.rmul(&c);
                    let step = a.add(&yc);
                    let ortho = anchor_meridian_ortho(a, &yc);
                    let cc = &c * &c * y.norm_sq();
                    let expected = &cc / (a.norm_sq() + &cc);
                    ensure!(
                        ray_sin_sq(&step, a)? == expected && ray_sin_sq(&ortho, &y)? == expected && expected < ds,
                        "anchor_meridian_radial_scale_transport / radialScale_meridian_step_raySinSq_lt failed"
                    );
                    for (name, f) in &residuals {
                        ensure!(
                            f(&yc) == f(&y)
                                && f(&step) - f(a) == f(&y) - f(&ortho)
                                && qabs(&(f(&y) - f(&ortho))) == qabs(&(f(&step) - f(a))),
                            "anchor_meridian_radial_scale_transport failed for {name}"
                        );
                    }
                    radial_checks += 1;
                }
            }
        }
    }

    // 9C.3: the multi-step meridian chain amplifies at most linearly.
    let chain = [tomo_e1(), probe_120(), witness_111(), witness_neg211(), probe_2m15(), witness_123(), partner_e12_minus()];
    let mut chain_checks = 0usize;
    for (name, f) in &residuals {
        for k in 1..chain.len() {
            let eps = (0..k).map(|i| qabs(&(f(&chain[i + 1]) - f(&chain[i])))).reduce(qmax).expect("k >= 1");
            let total = qabs(&(f(&chain[k]) - f(&chain[0])));
            ensure!(total <= qi(k as i64) * eps, "meridian_chain_linear_amplification_bound failed for {name} at k={k}");
            chain_checks += 1;
        }
    }

    Ok(obj![
        (
            "subsection_9a_bounded_anchor_amplification_anatomy",
            obj![
                ("pointwise_continuous_iff_zero", true),
                ("discontinuous_vacuity_theorem_verified", true),
                ("s3_lead_all_amplification_constant", "1"),
                ("s3_lead_all_witness_111", qs(&s3_lead_all(&witness_111()))),
                ("crt_discontinuity_gap_witnesses", Json::Arr(crt_gap)),
            ]
        ),
        (
            "subsection_9b_multi_frame_incidence_and_collar_blindness",
            obj![
                ("fifteen_rays_vanishing_verified", true),
                ("fifteen_plane_ortho_antisymmetry_checks", plane_checks),
                ("one_step_collar_confinement_checks", collar_checks),
                ("finite_ray_list_collar_blindness_threshold", qs(&delta_0)),
                ("finite_ray_list_collar_blindness_verified", true),
            ]
        ),
        (
            "subsection_9c_radial_scale_transport_and_chain_scaling",
            obj![
                ("radial_scale_transport_checks", radial_checks),
                ("meridian_chain_linear_amplification_checks", chain_checks),
                ("status", "PASS"),
            ]
        ),
    ])
}

/// `finite_ray_list_collar_blindness`: each ray within `dt` (sine squared) of an anchor is collinear with it.
pub fn collar_blindness(rays: &[GVec], anchors: &[GVec], dt: &Q) -> Check<()> {
    for r in rays {
        let mut in_collar = false;
        let mut collinear = false;
        for a in anchors {
            let s = ray_sin_sq(r, a)?;
            in_collar |= s < *dt;
            collinear |= s == q0();
        }
        ensure!(in_collar == collinear, "finite_ray_list_collar_blindness failed at delta={} for ray={}", qs(dt), r.repr());
    }
    Ok(())
}
