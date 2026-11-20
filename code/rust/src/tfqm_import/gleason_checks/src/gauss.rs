//! Gaussian rationals `re + i im` and vectors in Q(i)^3.
//!
//! AuthorityEffect: None. Exact arithmetic only.

use crate::exact::{q0, q1, q_repr, qi, Q};
use crate::{fail, Check};
use num_traits::{Signed, Zero};
use std::ops::{Add, Mul, Neg, Sub};

/// A Gaussian rational `re + i im` with `re, im` in Q.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GaussRat {
    pub re: Q,
    pub im: Q,
}

impl GaussRat {
    pub fn new(re: Q, im: Q) -> Self {
        GaussRat { re, im }
    }
    /// `re + i im` from integers.
    pub fn of(re: i64, im: i64) -> Self {
        GaussRat { re: qi(re), im: qi(im) }
    }
    /// The real number `re`.
    pub fn real(re: Q) -> Self {
        GaussRat { re, im: q0() }
    }
    pub fn zero() -> Self {
        GaussRat { re: q0(), im: q0() }
    }
    pub fn one() -> Self {
        GaussRat { re: q1(), im: q0() }
    }
    pub fn i() -> Self {
        GaussRat { re: q0(), im: q1() }
    }
    pub fn conj(&self) -> Self {
        GaussRat { re: self.re.clone(), im: -self.im.clone() }
    }
    /// `|z|^2 = re^2 + im^2`.
    pub fn norm_sq(&self) -> Q {
        &self.re * &self.re + &self.im * &self.im
    }
    /// `|re| + |im|`, a rational upper bound for `|z|`.
    pub fn l1_abs(&self) -> Q {
        self.re.abs() + self.im.abs()
    }
    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
    /// `z / w`; an error when `w = 0`.
    pub fn div(&self, w: &GaussRat) -> Check<GaussRat> {
        let ns = w.norm_sq();
        if ns.is_zero() {
            fail!("division by zero GaussRat");
        }
        let num = self * &w.conj();
        Ok(GaussRat { re: num.re / &ns, im: num.im / ns })
    }
    /// `GaussRat(re=Fraction(a, b), im=Fraction(c, d))`.
    pub fn repr(&self) -> String {
        format!("GaussRat(re={}, im={})", q_repr(&self.re), q_repr(&self.im))
    }
}

impl Add for &GaussRat {
    type Output = GaussRat;
    fn add(self, o: &GaussRat) -> GaussRat {
        GaussRat { re: &self.re + &o.re, im: &self.im + &o.im }
    }
}

impl Sub for &GaussRat {
    type Output = GaussRat;
    fn sub(self, o: &GaussRat) -> GaussRat {
        GaussRat { re: &self.re - &o.re, im: &self.im - &o.im }
    }
}

impl Mul for &GaussRat {
    type Output = GaussRat;
    fn mul(self, o: &GaussRat) -> GaussRat {
        GaussRat {
            re: &self.re * &o.re - &self.im * &o.im,
            im: &self.re * &o.im + &self.im * &o.re,
        }
    }
}

impl Neg for &GaussRat {
    type Output = GaussRat;
    fn neg(self) -> GaussRat {
        GaussRat { re: -self.re.clone(), im: -self.im.clone() }
    }
}

/// A vector `(x, y, z)` in Q(i)^3.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GVec {
    pub x: GaussRat,
    pub y: GaussRat,
    pub z: GaussRat,
}

impl GVec {
    pub fn new(x: GaussRat, y: GaussRat, z: GaussRat) -> Self {
        GVec { x, y, z }
    }
    /// The real vector `(x, y, z)`.
    pub fn real(x: Q, y: Q, z: Q) -> Self {
        GVec { x: GaussRat::real(x), y: GaussRat::real(y), z: GaussRat::real(z) }
    }
    /// The real integer vector `(x, y, z)`.
    pub fn ints(x: i64, y: i64, z: i64) -> Self {
        GVec::real(qi(x), qi(y), qi(z))
    }
    /// `(xr + i xi, yr + i yi, zr + i zi)`.
    pub fn gv(xr: i64, xi: i64, yr: i64, yi: i64, zr: i64, zi: i64) -> Self {
        GVec { x: GaussRat::of(xr, xi), y: GaussRat::of(yr, yi), z: GaussRat::of(zr, zi) }
    }
    pub fn coords(&self) -> [&GaussRat; 3] {
        [&self.x, &self.y, &self.z]
    }
    pub fn is_non_zero(&self) -> bool {
        !(self.x.is_zero() && self.y.is_zero() && self.z.is_zero())
    }
    pub fn add(&self, o: &GVec) -> GVec {
        GVec { x: &self.x + &o.x, y: &self.y + &o.y, z: &self.z + &o.z }
    }
    pub fn sub(&self, o: &GVec) -> GVec {
        GVec { x: &self.x - &o.x, y: &self.y - &o.y, z: &self.z - &o.z }
    }
    /// `c v`.
    pub fn smul(&self, c: &GaussRat) -> GVec {
        GVec { x: c * &self.x, y: c * &self.y, z: c * &self.z }
    }
    /// `c v` for a rational `c`.
    pub fn rmul(&self, c: &Q) -> GVec {
        self.smul(&GaussRat::real(c.clone()))
    }
    /// `<self, o> = sum conj(self_k) o_k`.
    pub fn inner(&self, o: &GVec) -> GaussRat {
        let a = &self.x.conj() * &o.x;
        let b = &self.y.conj() * &o.y;
        let c = &self.z.conj() * &o.z;
        &(&a + &b) + &c
    }
    /// `||v||^2`.
    pub fn norm_sq(&self) -> Q {
        self.x.norm_sq() + self.y.norm_sq() + self.z.norm_sq()
    }
    /// `GVec(x=GaussRat(...), y=GaussRat(...), z=GaussRat(...))`: the written form the
    /// finite-model receipt records for a vector.
    pub fn repr(&self) -> String {
        format!("GVec(x={}, y={}, z={})", self.x.repr(), self.y.repr(), self.z.repr())
    }
}

/// `||u - v||^2`.
pub fn dist_sq_vec(u: &GVec, v: &GVec) -> Q {
    u.sub(v).norm_sq()
}

/// `sin^2` of the angle between the rays of `u` and `v`:
/// `1 - |<u, v>|^2 / (||u||^2 ||v||^2)`. An error when either vector is zero.
pub fn ray_sin_sq(u: &GVec, v: &GVec) -> Check<Q> {
    let nu = u.norm_sq();
    let nv = v.norm_sq();
    if nu.is_zero() || nv.is_zero() {
        fail!("ray_sin_sq requires nonzero vectors");
    }
    Ok(q1() - u.inner(v).norm_sq() / (nu * nv))
}

/// The scalar `<u, v0> / ||u||^2` that projects `v0` onto the ray of `u` (zero when `u = 0`).
pub fn proj_scalar(u: &GVec, v0: &GVec) -> GaussRat {
    let nu = u.norm_sq();
    if nu.is_zero() {
        return GaussRat::zero();
    }
    let ip = u.inner(v0);
    GaussRat { re: ip.re / &nu, im: ip.im / nu }
}

/// The Hermitian cross product `conj(u x v)`, orthogonal to both `u` and `v`.
pub fn herm_cross(u: &GVec, v: &GVec) -> GVec {
    GVec {
        x: (&(&u.y * &v.z) - &(&u.z * &v.y)).conj(),
        y: (&(&u.z * &v.x) - &(&u.x * &v.z)).conj(),
        z: (&(&u.x * &v.y) - &(&u.y * &v.x)).conj(),
    }
}

/// Three nonzero pairwise-orthogonal vectors.
pub fn is_frame(u: &GVec, v: &GVec, w: &GVec) -> bool {
    u.is_non_zero()
        && v.is_non_zero()
        && w.is_non_zero()
        && u.inner(v).is_zero()
        && u.inner(w).is_zero()
        && v.inner(w).is_zero()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact::q;

    #[test]
    fn product_conjugate_and_division() {
        let a = GaussRat::of(1, 2);
        let b = GaussRat::of(3, -1);
        assert_eq!(&a * &b, GaussRat::of(5, 5));
        assert_eq!(a.conj(), GaussRat::of(1, -2));
        assert_eq!(a.norm_sq(), qi(5));
        assert_eq!((&a * &b).div(&b).unwrap(), a);
        assert!(a.div(&GaussRat::zero()).is_err());
    }

    #[test]
    fn inner_product_is_conjugate_linear_in_the_first_slot() {
        let u = GVec::gv(0, 1, 0, 0, 0, 0);
        let v = GVec::ints(1, 0, 0);
        assert_eq!(u.inner(&v), GaussRat::of(0, -1));
    }

    #[test]
    fn ray_sin_sq_of_orthogonal_equal_and_zero_rays() {
        assert_eq!(ray_sin_sq(&GVec::ints(1, 0, 0), &GVec::ints(0, 1, 0)).unwrap(), qi(1));
        assert_eq!(ray_sin_sq(&GVec::gv(1, 1, 0, 0, 0, 0), &GVec::gv(2, 2, 0, 0, 0, 0)).unwrap(), qi(0));
        assert_eq!(ray_sin_sq(&GVec::ints(1, 1, 1), &GVec::ints(1, 0, 0)).unwrap(), q(2, 3));
        assert!(ray_sin_sq(&GVec::ints(0, 0, 0), &GVec::ints(1, 0, 0)).is_err());
    }

    #[test]
    fn hermitian_cross_completes_a_frame() {
        let u = GVec::gv(1, 0, 2, 0, 1, 1);
        let v = GVec::ints(-2, 1, 0);
        let w = herm_cross(&u, &v);
        assert!(is_frame(&u, &v, &w));
        assert!(!is_frame(&u, &u, &w));
    }

    #[test]
    fn written_form() {
        assert_eq!(
            GVec::ints(0, -3, 2).repr(),
            "GVec(x=GaussRat(re=Fraction(0, 1), im=Fraction(0, 1)), y=GaussRat(re=Fraction(-3, 1), im=Fraction(0, 1)), z=GaussRat(re=Fraction(2, 1), im=Fraction(0, 1)))"
        );
    }
}
