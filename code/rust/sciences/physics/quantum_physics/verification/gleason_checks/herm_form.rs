//! Nine-parameter Hermitian forms on Q(i)^3 and 9-ray tomography.
//!
//! AuthorityEffect: None. Mirrors `HermForm3`, `quadRay` and `tomographyForm` in
//! `fm/lean/BornGaussianTomographyReduction.lean`.

use crate::exact::{q0, qi, Q};
use crate::gauss::GVec;
use crate::rays;
use num_traits::{Signed, Zero};

/// The Hermitian form with diagonal `d1, d2, d3` and off-diagonal entries `a_jk + i b_jk`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HermForm3 {
    pub d1: Q,
    pub d2: Q,
    pub d3: Q,
    pub a12: Q,
    pub b12: Q,
    pub a13: Q,
    pub b13: Q,
    pub a23: Q,
    pub b23: Q,
}

impl HermForm3 {
    /// The zero form.
    pub fn zero() -> Self {
        HermForm3 {
            d1: q0(),
            d2: q0(),
            d3: q0(),
            a12: q0(),
            b12: q0(),
            a13: q0(),
            b13: q0(),
            a23: q0(),
            b23: q0(),
        }
    }

    /// The real diagonal form `diag(d1, d2, d3)`.
    pub fn diag(d1: Q, d2: Q, d3: Q) -> Self {
        HermForm3 { d1, d2, d3, ..HermForm3::zero() }
    }

    pub fn trace(&self) -> Q {
        &self.d1 + &self.d2 + &self.d3
    }

    /// `|d1| + |d2| + |d3| + 2 (|a12| + |a13| + |a23| + |b12| + |b13| + |b23|)`.
    pub fn coeff_norm(&self) -> Q {
        let off = self.a12.abs() + self.a13.abs() + self.a23.abs() + self.b12.abs() + self.b13.abs() + self.b23.abs();
        self.d1.abs() + self.d2.abs() + self.d3.abs() + qi(2) * off
    }

    pub fn sub(&self, o: &HermForm3) -> HermForm3 {
        HermForm3 {
            d1: &self.d1 - &o.d1,
            d2: &self.d2 - &o.d2,
            d3: &self.d3 - &o.d3,
            a12: &self.a12 - &o.a12,
            b12: &self.b12 - &o.b12,
            a13: &self.a13 - &o.a13,
            b13: &self.b13 - &o.b13,
            a23: &self.a23 - &o.a23,
            b23: &self.b23 - &o.b23,
        }
    }
}

/// `<v, rho v>` for the form `rho`.
pub fn quad_num(rho: &HermForm3, v: &GVec) -> Q {
    let two = qi(2);
    let (x, y, z) = (&v.x, &v.y, &v.z);
    &rho.d1 * x.norm_sq() + &rho.d2 * y.norm_sq() + &rho.d3 * z.norm_sq()
        + &two * &rho.a12 * (&x.re * &y.re + &x.im * &y.im)
        - &two * &rho.b12 * (&x.re * &y.im - &x.im * &y.re)
        + &two * &rho.a13 * (&x.re * &z.re + &x.im * &z.im)
        - &two * &rho.b13 * (&x.re * &z.im - &x.im * &z.re)
        + &two * &rho.a23 * (&y.re * &z.re + &y.im * &z.im)
        - &two * &rho.b23 * (&y.re * &z.im - &y.im * &z.re)
}

/// `quadRay`: `<v, rho v> / ||v||^2`, and 0 at `v = 0`.
pub fn quad_ray(rho: &HermForm3, v: &GVec) -> Q {
    let ns = v.norm_sq();
    if ns.is_zero() {
        return q0();
    }
    quad_num(rho, v) / ns
}

/// `tomographyForm`: the unique form reconstructed from the values of `f` on the 9 anchors.
pub fn tomography_form(f: &dyn Fn(&GVec) -> Q) -> HermForm3 {
    let two = qi(2);
    let d1 = f(&rays::tomo_e1());
    let d2 = f(&rays::tomo_e2());
    let d3 = f(&rays::tomo_e3());
    HermForm3 {
        a12: f(&rays::tomo_e12()) - (&d1 + &d2) / &two,
        b12: (&d1 + &d2) / &two - f(&rays::tomo_e12i()),
        a13: f(&rays::tomo_e13()) - (&d1 + &d3) / &two,
        b13: (&d1 + &d3) / &two - f(&rays::tomo_e13i()),
        a23: f(&rays::tomo_e23()) - (&d2 + &d3) / &two,
        b23: (&d2 + &d3) / &two - f(&rays::tomo_e23i()),
        d1,
        d2,
        d3,
    }
}

/// `rayProj`: the rank-1 projector `v v^* / ||v||^2` (the zero form at `v = 0`).
pub fn ray_proj(v: &GVec) -> HermForm3 {
    let ns = v.norm_sq();
    if ns.is_zero() {
        return HermForm3::zero();
    }
    let (x, y, z) = (&v.x, &v.y, &v.z);
    HermForm3 {
        d1: x.norm_sq() / &ns,
        d2: y.norm_sq() / &ns,
        d3: z.norm_sq() / &ns,
        a12: (&x.re * &y.re + &x.im * &y.im) / &ns,
        b12: -(&x.re * &y.im - &x.im * &y.re) / &ns,
        a13: (&x.re * &z.re + &x.im * &z.im) / &ns,
        b13: -(&x.re * &z.im - &x.im * &z.re) / &ns,
        a23: (&y.re * &z.re + &y.im * &z.im) / &ns,
        b23: -(&y.re * &z.im - &y.im * &z.re) / &ns,
    }
}

/// The trace inner product `tr(rho sigma)`.
pub fn trace_inner(rho: &HermForm3, s: &HermForm3) -> Q {
    let off = &rho.a12 * &s.a12 + &rho.b12 * &s.b12 + &rho.a13 * &s.a13 + &rho.b13 * &s.b13 + &rho.a23 * &s.a23 + &rho.b23 * &s.b23;
    &rho.d1 * &s.d1 + &rho.d2 * &s.d2 + &rho.d3 * &s.d3 + qi(2) * off
}

/// The coefficients of `rayProj(v)` in the 9-anchor projector basis, keyed by anchor name in
/// the order of [`rays::nine_anchors`]: `quadRay(tomographyForm f, v) = sum_k c_k f(anchor_k)`.
pub fn nine_anchor_projector_expansion_coeffs(v: &GVec) -> Vec<(&'static str, Q)> {
    let pv = ray_proj(v);
    let two = qi(2);
    let c12 = &two * &pv.a12;
    let c12i = -&two * &pv.b12;
    let c13 = &two * &pv.a13;
    let c13i = -&two * &pv.b13;
    let c23 = &two * &pv.a23;
    let c23i = -&two * &pv.b23;
    vec![
        ("tomo_e1", &pv.d1 - (&c12 + &c12i + &c13 + &c13i) / &two),
        ("tomo_e2", &pv.d2 - (&c12 + &c12i + &c23 + &c23i) / &two),
        ("tomo_e3", &pv.d3 - (&c13 + &c13i + &c23 + &c23i) / &two),
        ("tomo_e12", c12),
        ("tomo_e12i", c12i),
        ("tomo_e13", c13),
        ("tomo_e13i", c13i),
        ("tomo_e23", c23),
        ("tomo_e23i", c23i),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact::q;

    fn sample() -> HermForm3 {
        HermForm3 {
            d1: q(1, 2),
            d2: q(1, 3),
            d3: q(1, 6),
            a12: q(1, 5),
            b12: q(-1, 7),
            a13: q(2, 9),
            b13: q(1, 11),
            a23: q(-1, 4),
            b23: q(1, 8),
        }
    }

    #[test]
    fn tomography_recovers_a_quadratic_form() {
        let rho = sample();
        assert_eq!(tomography_form(&|v: &GVec| quad_ray(&rho, v)), rho);
    }

    #[test]
    fn projector_expansion_and_trace_inner_agree_with_quad_ray() {
        let rho = sample();
        let anchors = rays::nine_anchors();
        for probe in [rays::witness_111(), rays::witness_p7(), rays::witness_123()] {
            let via_anchors: Q = nine_anchor_projector_expansion_coeffs(&probe)
                .iter()
                .zip(&anchors)
                .map(|((_, c), (_, a))| c * quad_ray(&rho, a))
                .fold(q0(), |s, t| s + t);
            assert_eq!(via_anchors, quad_ray(&rho, &probe));
            assert_eq!(trace_inner(&rho, &ray_proj(&probe)), quad_ray(&rho, &probe));
        }
    }

    #[test]
    fn zero_vector_conventions_and_norm() {
        assert_eq!(quad_ray(&sample(), &GVec::ints(0, 0, 0)), q0());
        assert_eq!(ray_proj(&GVec::ints(0, 0, 0)), HermForm3::zero());
        assert_eq!(sample().trace(), qi(1));
        assert_eq!(HermForm3::diag(q(-1, 2), qi(0), qi(0)).coeff_norm(), q(1, 2));
    }
}
