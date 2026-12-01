// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `python/mub6_d6_wall_attainment_exact.py` (modified per Apache-2.0 License section 4(b)).
//! Exact cyclotomic arithmetic for the d=6 wall attainment proof.
//!
//! `Cyc` is the cyclotomic field `Q(zeta_24)`: elements `sum_{k<8} a_k zeta^k`
//! with `Phi_24(x) = x^8 - x^4 + 1` (so `zeta^8 = zeta^4 - 1`). `L1` is the
//! degree-2 extension `K = Q(zeta_24)(sqrt5) = { p + q*sqrt5 : p, q in Cyc }`.

use num_rational::BigRational;
use num_traits::{One, Zero};

/// Build an integer rational.
pub fn ri(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

/// Build a rational n/d.
pub fn rq(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

/// Element of `Q(zeta_24)`: `sum_{k<8} a_k zeta^k`, `Phi_24(x) = x^8 - x^4 + 1`.
#[derive(Clone, Debug, PartialEq)]
pub struct Cyc {
    pub a: [BigRational; 8],
}

impl Cyc {
    pub fn zero() -> Self {
        Cyc {
            a: std::array::from_fn(|_| BigRational::zero()),
        }
    }

    /// The rational `x` embedded as a field element (coefficient of `zeta^0`).
    pub fn rat(x: BigRational) -> Self {
        let mut c = Cyc::zero();
        c.a[0] = x;
        c
    }

    /// `zeta^p` reduced into the basis (`p` taken mod 24). O(1) via the closed
    /// reductions of `Phi_24` (`zeta^8 = zeta^4 - 1`, `zeta^12 = -1`, ...).
    pub fn zeta(p: i32) -> Self {
        let p = p.rem_euclid(24) as usize;
        let mut c = Cyc::zero();
        match p {
            0..=7 => c.a[p] = BigRational::one(),
            8..=11 => {
                c.a[p - 4] = BigRational::one();
                c.a[p - 8] = ri(-1);
            }
            12..=19 => c.a[p - 12] = ri(-1),
            20..=23 => {
                c.a[p - 20] = BigRational::one();
                c.a[p - 16] = ri(-1);
            }
            _ => unreachable!(),
        }
        c
    }

    pub fn add(&self, o: &Cyc) -> Cyc {
        Cyc {
            a: std::array::from_fn(|i| &self.a[i] + &o.a[i]),
        }
    }

    pub fn sub(&self, o: &Cyc) -> Cyc {
        Cyc {
            a: std::array::from_fn(|i| &self.a[i] - &o.a[i]),
        }
    }

    pub fn neg(&self) -> Cyc {
        Cyc {
            a: std::array::from_fn(|i| -&self.a[i]),
        }
    }

    pub fn mul(&self, o: &Cyc) -> Cyc {
        let mut prod: [BigRational; 15] = std::array::from_fn(|_| BigRational::zero());
        for (i, x) in self.a.iter().enumerate() {
            if !x.is_zero() {
                for (j, y) in o.a.iter().enumerate() {
                    if !y.is_zero() {
                        prod[i + j] += x * y;
                    }
                }
            }
        }
        // Reduce zeta^k = zeta^{k-4} - zeta^{k-8} for k >= 8, high powers first.
        for k in (8..=14).rev() {
            if !prod[k].is_zero() {
                let v = prod[k].clone();
                prod[k - 4] += &v;
                prod[k - 8] -= &v;
                prod[k] = BigRational::zero();
            }
        }
        Cyc {
            a: std::array::from_fn(|i| prod[i].clone()),
        }
    }

    /// Complex conjugation: `zeta^k -> zeta^{-k}`.
    pub fn conj(&self) -> Cyc {
        let mut out = Cyc::zero();
        for (k, x) in self.a.iter().enumerate() {
            if !x.is_zero() {
                let zk = Cyc::zeta(-(k as i32));
                for i in 0..8 {
                    out.a[i] += x * &zk.a[i];
                }
            }
        }
        out
    }

    /// Multiplicative inverse, by solving the 8x8 multiply-by-self matrix
    /// against `e_0` with exact Gaussian elimination over the rationals.
    pub fn inv(&self) -> Cyc {
        // Columns of the multiply-by-self matrix: (self * e_k).
        let cols: [[BigRational; 8]; 8] = std::array::from_fn(|k| {
            let mut e = Cyc::zero();
            e.a[k] = BigRational::one();
            self.mul(&e).a
        });
        // Augmented rows: A[i] = [cols[0][i], ..., cols[7][i], (i==0)].
        let mut a: [[BigRational; 9]; 8] = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                if j < 8 {
                    cols[j][i].clone()
                } else if i == 0 {
                    BigRational::one()
                } else {
                    BigRational::zero()
                }
            })
        });
        for col in 0..8 {
            let piv = (col..8)
                .find(|&r| !a[r][col].is_zero())
                .expect("Cyc::inv on a non-invertible element");
            a.swap(col, piv);
            let pv = a[col][col].clone();
            for x in a[col].iter_mut() {
                *x /= &pv;
            }
            for r in 0..8 {
                if r != col && !a[r][col].is_zero() {
                    let f = a[r][col].clone();
                    for c in 0..9 {
                        let t = &f * &a[col][c];
                        a[r][c] -= t;
                    }
                }
            }
        }
        Cyc {
            a: std::array::from_fn(|i| a[i][8].clone()),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.a.iter().all(|x| x.is_zero())
    }

    /// Multiply by a rational number coefficient-wise.
    pub fn mul_rat(&self, r: &BigRational) -> Cyc {
        Cyc {
            a: std::array::from_fn(|i| &self.a[i] * r),
        }
    }
}

// Named field constants (functions — BigRational is not const-constructible).
pub fn c1() -> Cyc {
    Cyc::rat(ri(1))
}
pub fn sqrt2() -> Cyc {
    Cyc::zeta(3).add(&Cyc::zeta(-3))
}
pub fn sqrt3() -> Cyc {
    Cyc::zeta(2).add(&Cyc::zeta(-2))
}
pub fn sqrt6() -> Cyc {
    sqrt2().mul(&sqrt3())
}
/// The imaginary unit `i = zeta^6`.
pub fn icyc() -> Cyc {
    Cyc::zeta(6)
}
/// `omega = zeta^8 = e^{2*pi*i/3}`.
pub fn omega() -> Cyc {
    Cyc::zeta(8)
}

/// Element of `K = Q(zeta_24)(sqrt5)`: `p + q*sqrt5` with `p, q in Cyc`.
#[derive(Clone, Debug, PartialEq)]
pub struct L1 {
    pub p: Cyc,
    pub q: Cyc,
}

impl L1 {
    pub fn new(p: Cyc, q: Cyc) -> Self {
        L1 { p, q }
    }

    /// Embed a `Cyc` (the `sqrt5` part is zero).
    pub fn from_cyc(p: Cyc) -> Self {
        L1 { p, q: Cyc::zero() }
    }

    pub fn rat(x: BigRational) -> Self {
        L1 {
            p: Cyc::rat(x),
            q: Cyc::zero(),
        }
    }

    pub fn add(&self, o: &L1) -> L1 {
        L1 {
            p: self.p.add(&o.p),
            q: self.q.add(&o.q),
        }
    }

    pub fn sub(&self, o: &L1) -> L1 {
        L1 {
            p: self.p.sub(&o.p),
            q: self.q.sub(&o.q),
        }
    }

    pub fn neg(&self) -> L1 {
        L1 {
            p: self.p.neg(),
            q: self.q.neg(),
        }
    }

    pub fn mul(&self, o: &L1) -> L1 {
        // (p1 p2 + 5 q1 q2, p1 q2 + q1 p2)
        let q1q2_five = self.q.mul(&o.q).mul_rat(&ri(5));
        L1 {
            p: self.p.mul(&o.p).add(&q1q2_five),
            q: self.p.mul(&o.q).add(&self.q.mul(&o.p)),
        }
    }

    /// Complex conjugation (componentwise; `sqrt5` is real).
    pub fn conj(&self) -> L1 {
        L1 {
            p: self.p.conj(),
            q: self.q.conj(),
        }
    }

    pub fn inv(&self) -> L1 {
        // den = (p^2 - 5 q^2)^{-1};  inv = (p*den, -(q*den)) = (p - q*sqrt5)/(p^2 - 5 q^2)
        let q2_five = self.q.mul(&self.q).mul_rat(&ri(5));
        let den = self.p.mul(&self.p).sub(&q2_five).inv();
        L1 {
            p: self.p.mul(&den),
            q: self.q.mul(&den).neg(),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.p.is_zero() && self.q.is_zero()
    }
}

/// Exact sign test for the real number `alpha + beta*sqrt(d)` (`d > 0` non-square):
/// returns `true` iff it is strictly positive.
pub fn pos_quad(alpha: &BigRational, beta: &BigRational, d: i64) -> bool {
    let zero = BigRational::zero();
    if *alpha >= zero && *beta >= zero {
        return *alpha > zero || *beta > zero;
    }
    if *alpha <= zero && *beta <= zero {
        return false;
    }
    let dd = BigRational::from_integer(d.into());
    let a2 = alpha * alpha;
    let b2 = beta * beta;
    let db2 = &dd * &b2;
    if *alpha > zero {
        // beta < 0
        a2 > db2
    } else {
        // alpha < 0, beta > 0
        db2 > a2
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sqrt2_squared_is_two() {
        let s2 = sqrt2();
        assert_eq!(s2.mul(&s2), Cyc::rat(ri(2)));
    }

    #[test]
    fn sqrt3_squared_is_three() {
        let s3 = sqrt3();
        assert_eq!(s3.mul(&s3), Cyc::rat(ri(3)));
    }

    #[test]
    fn sqrt6_is_sqrt2_times_sqrt3_and_squares_to_six() {
        assert_eq!(sqrt6(), sqrt2().mul(&sqrt3()));
        assert_eq!(sqrt6().mul(&sqrt6()), Cyc::rat(ri(6)));
    }

    #[test]
    fn zeta24_reduction_zeta8_is_zeta4_minus_one() {
        // Phi_24: zeta^8 = zeta^4 - 1.
        assert_eq!(Cyc::zeta(8), Cyc::zeta(4).sub(&Cyc::rat(ri(1))));
    }

    #[test]
    fn icyc_squared_is_minus_one() {
        let i = icyc();
        assert_eq!(i.mul(&i), Cyc::rat(ri(-1)));
    }

    #[test]
    fn conj_of_zeta_is_its_inverse_power() {
        assert_eq!(Cyc::zeta(5).conj(), Cyc::zeta(-5));
    }

    #[test]
    fn inv_times_self_is_one() {
        let x = Cyc::rat(ri(3)).add(&sqrt2()); // 3 + sqrt2
        assert_eq!(x.mul(&x.inv()), Cyc::rat(ri(1)));
    }

    #[test]
    fn rq_helper_used() {
        // 1/2 + 1/2 = 1 as Cyc rationals
        let half = Cyc::rat(rq(1, 2));
        assert_eq!(half.add(&half), Cyc::rat(ri(1)));
    }

    #[test]
    fn l1_sqrt5_squared_is_five() {
        let s5 = L1::new(Cyc::zero(), Cyc::rat(ri(1))); // sqrt5
        assert_eq!(s5.mul(&s5), L1::rat(ri(5)));
    }

    #[test]
    fn l1_inv_times_self_is_one() {
        let s5 = L1::new(Cyc::zero(), Cyc::rat(ri(1)));
        let x = L1::rat(ri(2)).add(&s5); // 2 + sqrt5
        assert_eq!(x.mul(&x.inv()), L1::rat(ri(1)));
    }

    #[test]
    fn pos_quad_signs() {
        assert!(pos_quad(&ri(9), &ri(3), 3)); // 9 + 3sqrt3 > 0
        assert!(pos_quad(&ri(9), &ri(-3), 3)); // 9 - 3sqrt3 ~= 3.8 > 0
        assert!(pos_quad(&rq(13, 20), &rq(-1, 10), 6)); // (13 - 2sqrt6)/20 > 0
        assert!(pos_quad(&ri(-1), &ri(1), 3)); // -1 + sqrt3 ~= 0.73 > 0
        assert!(!pos_quad(&ri(-9), &ri(3), 3)); // -9 + 3sqrt3 ~= -3.8 < 0
        assert!(!pos_quad(&ri(-1), &ri(-1), 6)); // both negative
    }
}
