//! The named rays of the finite Gleason model and the ray constructions built from them.
//!
//! AuthorityEffect: None. Each function mirrors the Lean definition named in its comment
//! (`fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`).

use crate::exact::{q, q1, qi, Q};
use crate::gauss::{GVec, GaussRat};

pub fn tomo_e1() -> GVec {
    GVec::ints(1, 0, 0)
}
pub fn tomo_e2() -> GVec {
    GVec::ints(0, 1, 0)
}
pub fn tomo_e3() -> GVec {
    GVec::ints(0, 0, 1)
}
pub fn tomo_e12() -> GVec {
    GVec::ints(1, 1, 0)
}
pub fn tomo_e12i() -> GVec {
    GVec::gv(1, 0, 0, 1, 0, 0)
}
pub fn tomo_e13() -> GVec {
    GVec::ints(1, 0, 1)
}
pub fn tomo_e13i() -> GVec {
    GVec::gv(1, 0, 0, 0, 0, 1)
}
pub fn tomo_e23() -> GVec {
    GVec::ints(0, 1, 1)
}
pub fn tomo_e23i() -> GVec {
    GVec::gv(0, 0, 1, 0, 0, 1)
}

/// The 9 tomography anchors, named, in the receipt's order.
pub fn nine_anchors() -> Vec<(&'static str, GVec)> {
    vec![
        ("tomo_e1", tomo_e1()),
        ("tomo_e2", tomo_e2()),
        ("tomo_e3", tomo_e3()),
        ("tomo_e12", tomo_e12()),
        ("tomo_e12i", tomo_e12i()),
        ("tomo_e13", tomo_e13()),
        ("tomo_e13i", tomo_e13i()),
        ("tomo_e23", tomo_e23()),
        ("tomo_e23i", tomo_e23i()),
    ]
}

pub fn partner_e12_minus() -> GVec {
    GVec::ints(1, -1, 0)
}
pub fn partner_e12i_minus() -> GVec {
    GVec::gv(1, 0, 0, -1, 0, 0)
}
pub fn partner_e13_minus() -> GVec {
    GVec::ints(1, 0, -1)
}
pub fn partner_e13i_minus() -> GVec {
    GVec::gv(1, 0, 0, 0, 0, -1)
}
pub fn partner_e23_minus() -> GVec {
    GVec::ints(0, 1, -1)
}
pub fn partner_e23i_minus() -> GVec {
    GVec::gv(0, 0, 1, 0, 0, -1)
}

/// The 6 orthogonal bisector partners that complete the anchors into frames.
pub fn six_partners() -> Vec<(&'static str, GVec)> {
    vec![
        ("partner_e12_minus", partner_e12_minus()),
        ("partner_e12i_minus", partner_e12i_minus()),
        ("partner_e13_minus", partner_e13_minus()),
        ("partner_e13i_minus", partner_e13i_minus()),
        ("partner_e23_minus", partner_e23_minus()),
        ("partner_e23i_minus", partner_e23i_minus()),
    ]
}

/// The 9 anchors as a list.
pub fn nine_anchor_list() -> Vec<GVec> {
    nine_anchors().into_iter().map(|(_, v)| v).collect()
}

/// The 9 anchors followed by the 6 partners (the 15 anchor-bisector rays).
pub fn fifteen_rays() -> Vec<GVec> {
    nine_anchors().into_iter().chain(six_partners()).map(|(_, v)| v).collect()
}

pub fn witness_111() -> GVec {
    GVec::ints(1, 1, 1)
}
pub fn witness_neg211() -> GVec {
    GVec::ints(-2, 1, 1)
}
pub fn probe_120() -> GVec {
    GVec::ints(1, 2, 0)
}
pub fn probe_2m15() -> GVec {
    GVec::ints(2, -1, 5)
}
pub fn witness_123() -> GVec {
    GVec::ints(1, 2, 3)
}
pub fn witness_p7() -> GVec {
    GVec::gv(1, 0, 2, 0, 1, 1)
}
pub fn witness_p11() -> GVec {
    GVec::ints(1, 3, 1)
}

/// `(1, 1/(3k), (1 + i)/(3k))`.
pub fn perturb_pos_ray(k: i64) -> GVec {
    let d = q(1, 3 * k);
    GVec::new(GaussRat::one(), GaussRat::real(d.clone()), GaussRat::new(d.clone(), d))
}

/// `(1, (1 + i)/(3k), 0)`.
pub fn perturb_neg_ray(k: i64) -> GVec {
    let d = q(1, 3 * k);
    GVec::new(GaussRat::one(), GaussRat::new(d.clone(), d), GaussRat::zero())
}

/// `crtApproachE1`: `(1 + 9 (m + 1), 1, 1)`, approaching `tomo_e1` while `s3_lead_all = 1`.
pub fn crt_approach_e1(m: i64) -> GVec {
    GVec::ints(1 + 9 * (m + 1), 1, 1)
}

/// `(1 + t, 1, 1)`.
pub fn meridian_approach_e1(t: &Q) -> GVec {
    GVec::real(q1() + t, q1(), q1())
}

/// `(-2, 1 + t, 1 + t)`.
pub fn meridian_approach_e23(t: &Q) -> GVec {
    GVec::real(qi(-2), q1() + t, q1() + t)
}

/// `eqOrtho`: the equatorial partner `(0, -conj(y.z), conj(y.y))` in `e1^perp`.
pub fn eq_ortho(y: &GVec) -> GVec {
    GVec::new(GaussRat::zero(), -&y.z.conj(), y.y.conj())
}

/// `pironStep`: `e1 + y + lam eqOrtho(y)`.
pub fn piron_step(y: &GVec, lam: &GaussRat) -> GVec {
    tomo_e1().add(y).add(&eq_ortho(y).smul(lam))
}

/// `pironPartner`: the orthogonal partner of `pironStep(y, lam)` in `span(e1 + y, eqOrtho(y))`.
pub fn piron_partner(y: &GVec, lam: &GaussRat) -> GVec {
    let ny = y.norm_sq();
    let c1 = -&(&(&lam.conj() * lam) * &GaussRat::real(ny.clone()));
    let c2 = &GaussRat::real(q1() + ny) * lam;
    tomo_e1().add(y).smul(&c1).add(&eq_ortho(y).smul(&c2))
}

/// `meridianOrtho`: `-N(y) e1 + y`, the partner of `e1 + y` in `span(e1, y)`.
pub fn meridian_ortho(y: &GVec) -> GVec {
    tomo_e1().rmul(&-y.norm_sq()).add(y)
}

/// `kelvinEq`: `-(1 / N(y)) y`.
pub fn kelvin_eq(y: &GVec) -> GVec {
    y.rmul(&(-q1() / y.norm_sq()))
}

/// `anchorMeridianStep`: `a + y` for `y` orthogonal to `a`.
pub fn anchor_meridian_step(a: &GVec, y: &GVec) -> GVec {
    a.add(y)
}

/// `anchorMeridianOrtho`: `-N(y) a + N(a) y`, the partner of `a + y` in `span(a, y)`.
pub fn anchor_meridian_ortho(a: &GVec, y: &GVec) -> GVec {
    a.rmul(&-y.norm_sq()).add(&y.rmul(&a.norm_sq()))
}

/// `anchorKelvinEq`: `-(N(a) / N(y)) y`.
pub fn anchor_kelvin_eq(a: &GVec, y: &GVec) -> GVec {
    y.rmul(&-(a.norm_sq() / y.norm_sq()))
}

/// `y + t eqOrtho(y)`.
pub fn eq_tangent_step(y: &GVec, t: &Q) -> GVec {
    y.add(&eq_ortho(y).rmul(t))
}

/// `((k^2 - 1)/(k^2 + 1)) y + (2k/(k^2 + 1)) eqOrtho(y)`.
pub fn pythag_eq_rot(y: &GVec, k: i64) -> GVec {
    let k2 = k * k;
    y.rmul(&q(k2 - 1, k2 + 1)).add(&eq_ortho(y).rmul(&q(2 * k, k2 + 1)))
}

/// `(a, b, 0)`.
pub fn gaussian_halving_base(a: i64, b: i64) -> GVec {
    GVec::ints(a, b, 0)
}

/// `(-b, a, 0)`.
pub fn gaussian_halving_ortho(a: i64, b: i64) -> GVec {
    GVec::ints(-b, a, 0)
}

/// `(a, b, a + i b)`.
pub fn gaussian_halving_pos(a: i64, b: i64) -> GVec {
    GVec::new(GaussRat::of(a, 0), GaussRat::of(b, 0), GaussRat::of(a, b))
}

/// `(a, b, -(a + i b))`.
pub fn gaussian_halving_neg(a: i64, b: i64) -> GVec {
    GVec::new(GaussRat::of(a, 0), GaussRat::of(b, 0), -&GaussRat::of(a, b))
}

/// `meridianGridRay`: `(k - j, j, 0)`.
pub fn meridian_grid_ray(k: i64, j: i64) -> GVec {
    GVec::ints(k - j, j, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gauss::{is_frame, ray_sin_sq};

    #[test]
    fn anchors_and_partners_complete_into_frames() {
        assert!(is_frame(&tomo_e3(), &tomo_e12(), &partner_e12_minus()));
        assert!(is_frame(&tomo_e3(), &tomo_e12i(), &partner_e12i_minus()));
        assert!(is_frame(&tomo_e1(), &tomo_e23i(), &partner_e23i_minus()));
        assert_eq!(fifteen_rays().len(), 15);
    }

    #[test]
    fn meridian_constructions_are_orthogonal() {
        let y = GVec::gv(0, 0, 1, 2, -1, 1);
        assert!(is_frame(&tomo_e1(), &y, &eq_ortho(&y)));
        assert!(is_frame(&tomo_e1().add(&y), &eq_ortho(&y), &meridian_ortho(&y)));
        let lam = GaussRat::new(q(1, 2), q(1, 3));
        assert!(is_frame(&piron_step(&y, &lam), &piron_partner(&y, &lam), &meridian_ortho(&y)));
        let a = tomo_e12();
        let ya = partner_e12_minus().rmul(&q(2, 5));
        assert!(anchor_meridian_step(&a, &ya).inner(&anchor_meridian_ortho(&a, &ya)).is_zero());
    }

    #[test]
    fn crt_sequence_approaches_e1() {
        assert_eq!(ray_sin_sq(&crt_approach_e1(0), &tomo_e1()).unwrap(), q(2, 102));
    }
}
