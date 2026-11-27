//! TFQ-1057 section 10: the projective quadratic triangle inequality, single-step meridian
//! bounds, the `k(delta) -> infinity` step-count lower bounds, and sublinear versus `1/k`
//! chain drift.
//!
//! AuthorityEffect: None. Exact checks on fixed rays and finite `delta` grids.

use crate::exact::{pow2, q, q1, qabs, qi, qmax, qmin_of, qs, Q};
use crate::gauss::{dist_sq_vec, herm_cross, proj_scalar, ray_sin_sq, GVec, GaussRat};
use crate::json::Json;
use crate::rays::*;
use crate::tfq_1057_s9::{probe_seeds, radial_scale_factor};
use crate::{ensure, fail, obj, Check};
use num_traits::Signed;

fn positive(delta: &Q) -> Check<()> {
    if !delta.is_positive() {
        fail!("delta must be positive");
    }
    Ok(())
}

/// The least `k >= 1` with `2^(k+1) (4 delta) >= delta_0`.
pub fn min_k_dyadic_triangle(delta_0: &Q, delta: &Q) -> Check<i64> {
    positive(delta)?;
    let mut k = 1u32;
    while pow2(k + 1) * (qi(4) * delta) < *delta_0 {
        k += 1;
    }
    Ok(k as i64)
}

/// The least `k >= 1` with `4^k >= delta_0 / (4 delta)`.
pub fn min_k_half_log2(delta_0: &Q, delta: &Q) -> Check<i64> {
    positive(delta)?;
    let ratio = delta_0 / (qi(4) * delta);
    let mut k = 1u32;
    while pow2(2 * k) < ratio {
        k += 1;
    }
    Ok(k as i64)
}

/// The least `k >= 1` with `k^2 (4 delta) >= delta_0`.
pub fn min_k_sqrt(delta_0: &Q, delta: &Q) -> Check<i64> {
    positive(delta)?;
    let mut k = 1i64;
    while qi(k * k) * (qi(4) * delta) < *delta_0 {
        k += 1;
    }
    Ok(k)
}

/// `linearDriftChain`: `k eps`.
pub fn linear_drift_chain(eps: &Q, k: i64) -> Q {
    qi(k) * eps
}

fn min_sin(w: &GVec, anchors: &[GVec]) -> Check<Q> {
    let vals = anchors.iter().map(|a| ray_sin_sq(w, a)).collect::<Check<Vec<Q>>>()?;
    Ok(qmin_of(vals).expect("nonempty anchors"))
}

/// Verify section 10.
pub fn verify() -> Check<Json> {
    let nine = nine_anchor_list();
    let fifteen = fifteen_rays();
    let pool = [
        tomo_e1(),
        tomo_e2(),
        tomo_e3(),
        tomo_e12(),
        tomo_e23i(),
        partner_e12_minus(),
        partner_e23_minus(),
        witness_111(),
        witness_neg211(),
        probe_120(),
        probe_2m15(),
        witness_123(),
        witness_p7(),
        witness_p11(),
        perturb_pos_ray(1),
        crt_approach_e1(0),
    ];

    // 10A.1: Euclidean and projective quadratic triangle inequalities.
    let (mut euclid, mut proj) = (0usize, 0usize);
    let two = qi(2);
    for u in &pool {
        for v in &pool {
            let up = u.smul(&proj_scalar(u, v));
            ensure!(
                up.norm_sq() == v.norm_sq() * (q1() - ray_sin_sq(u, v)?) && up.norm_sq() <= v.norm_sq(),
                "normSqVec_projScalar_smul / normSqVec_projScalar_smul_le failed"
            );
            for w in &pool {
                let mid = u.sub(v).sub(&v.sub(w)).norm_sq();
                let (duv, dvw, duw) = (dist_sq_vec(u, v), dist_sq_vec(v, w), dist_sq_vec(u, w));
                ensure!(
                    &two * &duv + &two * &dvw - &duw == mid && duw <= &two * &duv + &two * &dvw,
                    "two_mul_distSqVec_add_sub_distSqVec / distSqVec_le_two_mul_add failed"
                );
                euclid += 1;
                ensure!(
                    ray_sin_sq(u, w)? <= &two * (ray_sin_sq(u, v)? + ray_sin_sq(v, w)?),
                    "raySinSq_le_two_mul_add failed for u={}, v={}, w={}",
                    u.repr(),
                    v.repr(),
                    w.repr()
                );
                proj += 1;
            }
        }
    }

    // 10A.2: single-step meridian-Kelvin and opposite-meridian double-angle bounds.
    let mut single = 0usize;
    for a in &fifteen {
        for seed in probe_seeds() {
            let y = herm_cross(a, &seed);
            if !y.is_non_zero() {
                continue;
            }
            for delta in [q(1, 2), q(1, 10), q(1, 100), q(1, 1000)] {
                let c = radial_scale_factor(a, &y, &delta);
                let yc = y.rmul(&c);
                let yc_neg = yc.smul(&GaussRat::of(-1, 0));
                let step_pos = a.add(&yc);
                let step_neg = a.sub(&yc);
                let ortho_pos = anchor_meridian_ortho(a, &yc);
                let ortho_neg = anchor_meridian_ortho(a, &yc_neg);
                let t = ray_sin_sq(&step_pos, a)?;
                let dbl = qi(4) * &t * (q1() - &t);
                let so = ray_sin_sq(&ortho_pos, &y)?;
                ensure!(
                    t.is_positive()
                        && t < delta
                        && so == t
                        && so < delta
                        && so < qi(4) * &delta
                        && ray_sin_sq(&step_pos, &step_neg)? == dbl
                        && ray_sin_sq(&ortho_pos, &ortho_neg)? == dbl
                        && dbl <= qi(4) * &t
                        && dbl < qi(4) * &delta,
                    "anchorMeridianStep_sub_raySinSq_eq_four_mul / radialScale_meridianOrtho_raySinSq_lt_four_mul failed"
                );
                single += 1;
            }
        }
    }

    // 10A.3: chain endpoint displacement bound.
    let chain = [tomo_e1(), probe_120(), witness_111(), witness_neg211(), probe_2m15(), witness_123(), partner_e12_minus()];
    let mut endpoint = 0usize;
    for k in 1..chain.len() {
        let steps = (0..k).map(|i| ray_sin_sq(&chain[i + 1], &chain[i])).collect::<Check<Vec<Q>>>()?;
        let s = steps.into_iter().reduce(qmax).expect("k >= 1");
        let lhs = ray_sin_sq(&chain[k], &chain[0])?;
        let tight = (pow2(k as u32 + 1) - qi(2)) * &s;
        let loose = pow2(k as u32 + 1) * &s;
        ensure!(lhs <= tight && tight <= loose, "chain_raySinSq_endpoint_le failed at k={k}");
        endpoint += 1;
    }

    let axes = [tomo_e1(), tomo_e2(), tomo_e3()];
    let (w111, w123) = (witness_111(), witness_123());
    let m111_t9 = min_sin(&w111, &nine)?;
    let m111_t15 = min_sin(&w111, &fifteen)?;
    let m111_ax = min_sin(&w111, &axes)?;
    let m123_t9 = min_sin(&w123, &nine)?;
    let m123_t15 = min_sin(&w123, &fifteen)?;
    let m123_ax = min_sin(&w123, &axes)?;
    ensure!(
        m111_ax == q(2, 3)
            && m111_t9 == q(1, 3)
            && m111_t15 == q(1, 3)
            && m123_ax == q(5, 14)
            && m123_t9 == q(3, 28)
            && m123_t15 == q(3, 28)
            && m123_t15 >= q(1, 14),
        "Unexpected witness_111 / witness_123 anchor distance lower bounds"
    );

    let deltas = [q(1, 10), q(1, 100), q(1, 1000), q(1, 10000)];
    let regimes = [
        ("witness_111_to_axes_2_3", q(2, 3)),
        ("witness_111_to_t9_t15_1_3", q(1, 3)),
        ("witness_123_to_axes_5_14", q(5, 14)),
        ("witness_123_to_t15_1_14", q(1, 14)),
    ];
    let mut table = Vec::new();
    for (name, d0) in &regimes {
        let mut rows = Vec::new();
        let (mut pd, mut ph, mut ps) = (0i64, 0i64, 0i64);
        let (mut first, mut last) = ((0i64, 0i64), (0i64, 0i64));
        for (idx, delta) in deltas.iter().enumerate() {
            let kd = min_k_dyadic_triangle(d0, delta)?;
            let kh = min_k_half_log2(d0, delta)?;
            let ks = min_k_sqrt(d0, delta)?;
            let k0 = kd - 1;
            ensure!(
                (kd == 1 || *delta < d0 / (qi(4) * pow2(k0 as u32 + 1)))
                    && *delta >= d0 / (qi(4) * pow2(kd as u32 + 1))
                    && kd >= pd
                    && kh >= ph
                    && ks >= ps,
                "Step-count lower bound monotonicity/threshold check failed for {name} at delta={}",
                qs(delta)
            );
            (pd, ph, ps) = (kd, kh, ks);
            if idx == 0 {
                first = (kd, ks);
            }
            last = (kd, ks);
            rows.push(obj![
                ("delta", qs(delta)),
                ("excluded_uniform_k0", k0),
                ("min_k_dyadic_triangle", kd),
                ("min_k_half_log2", kh),
                ("min_k_sqrt", ks),
            ]);
        }
        ensure!(last.0 > first.0 && last.1 > first.1, "Expected strict growth of k(delta) for {name}");
        table.push((name.to_string(), Json::Arr(rows)));
    }

    // 10B: sublinear drift versus the 1/k step-error counterexample.
    let mut certs = Vec::new();
    for gap in [q1(), q(1, 3), q(1, 14)] {
        for k in [1i64, 2, 5, 10, 100, 1000] {
            let eps = &gap / qi(k);
            for j in 0..k.min(5) {
                ensure!(
                    qabs(&(linear_drift_chain(&eps, j + 1) - linear_drift_chain(&eps, j))) == eps,
                    "linearDriftChain_constant_gap_of_inv_k_step step check failed"
                );
            }
            let total = linear_drift_chain(&eps, k) - linear_drift_chain(&eps, 0);
            let eps_sub = &gap / qi(k * k);
            let sub_total = linear_drift_chain(&eps_sub, k) - linear_drift_chain(&eps_sub, 0);
            ensure!(total == gap && sub_total == &gap / qi(k), "Sublinear vs 1/k drift comparison failed");
            if gap == q(1, 3) {
                certs.push(obj![
                    ("k", k.to_string()),
                    ("target_gap_delta", qs(&gap)),
                    ("inv_k_step_eps", qs(&eps)),
                    ("inv_k_terminal_gap", qs(&total)),
                    ("sublinear_inv_k2_step_eps", qs(&eps_sub)),
                    ("sublinear_terminal_drift", qs(&sub_total)),
                ]);
            }
        }
    }

    Ok(obj![
        (
            "subsection_10a_meridian_step_bound_and_triangle_no_go",
            obj![
                ("euclidean_quadratic_triangle_triples_checked", euclid),
                ("projective_ray_sin_sq_triangle_triples_checked", proj),
                ("single_step_meridian_bound_checks", single),
                ("chain_endpoint_bound_checks", endpoint),
                ("witness_111_min_ray_sin_sq_t9", qs(&m111_t9)),
                ("witness_111_min_ray_sin_sq_t15", qs(&m111_t15)),
                ("witness_123_min_ray_sin_sq_t9", qs(&m123_t9)),
                ("witness_123_min_ray_sin_sq_t15", qs(&m123_t15)),
                ("step_count_scaling_by_delta", Json::Obj(table)),
                ("uniform_step_bound_k0_excluded_as_delta_to_zero", true),
            ]
        ),
        (
            "subsection_10b_sublinear_vs_inv_k_chain_drift",
            obj![
                ("sublinear_drift_forces_zero_verified", true),
                ("inv_k_step_error_preserves_constant_gap_verified", true),
                ("inv_k_vs_sublinear_certificates", Json::Arr(certs)),
                ("status", "PASS"),
            ]
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact::q0;

    #[test]
    fn step_count_bounds() {
        assert_eq!(min_k_dyadic_triangle(&q(1, 3), &q(1, 10000)).unwrap(), 9);
        assert_eq!(min_k_sqrt(&q(1, 3), &q(1, 100)).unwrap(), 3);
        assert_eq!(min_k_half_log2(&q(2, 3), &q(1, 1000)).unwrap(), 4);
        assert!(min_k_sqrt(&q(1, 3), &q0()).is_err());
    }
}
