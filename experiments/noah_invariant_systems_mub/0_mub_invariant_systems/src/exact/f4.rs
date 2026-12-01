// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `verify_global_certificate.py` (modified per Apache-2.0 License section 4(b)).
//! Exact arithmetic in `F4 = Q(sqrt2, sqrt3)` on basis `(1, sqrt2, sqrt3, sqrt6)`,
//! and complex numbers over it (`Cf4`). Used by the global-wall certificate
//! verifier (the upper bound `max f <= W`).

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::exact::cyclotomic::ri;

/// Basis product table: `B[i]*B[j] = (k, m)` meaning `m * B[k]`
/// (`sqrt2*sqrt3 = sqrt6`, `sqrt2*sqrt6 = 2 sqrt3`, ...).
pub const F4_MULT: [[(usize, i64); 4]; 4] = [
    [(0, 1), (1, 1), (2, 1), (3, 1)],
    [(1, 1), (0, 2), (3, 1), (2, 2)],
    [(2, 1), (3, 1), (0, 3), (1, 3)],
    [(3, 1), (2, 2), (1, 3), (0, 6)],
];

/// An element `c0 + c1*sqrt2 + c2*sqrt3 + c3*sqrt6` of `Q(sqrt2, sqrt3)`.
#[derive(Clone, Debug, PartialEq)]
pub struct F4(pub [BigRational; 4]);

impl F4 {
    pub fn zero() -> F4 {
        F4(std::array::from_fn(|_| BigRational::zero()))
    }

    /// Integer-component element.
    pub fn int(c0: i64, c1: i64, c2: i64, c3: i64) -> F4 {
        F4([ri(c0), ri(c1), ri(c2), ri(c3)])
    }

    pub fn from_comps(comps: [BigRational; 4]) -> F4 {
        F4(comps)
    }

    pub fn add(&self, o: &F4) -> F4 {
        F4(std::array::from_fn(|i| &self.0[i] + &o.0[i]))
    }

    pub fn sub(&self, o: &F4) -> F4 {
        F4(std::array::from_fn(|i| &self.0[i] - &o.0[i]))
    }

    pub fn neg(&self) -> F4 {
        F4(std::array::from_fn(|i| -&self.0[i]))
    }

    pub fn mul(&self, o: &F4) -> F4 {
        let mut out: [BigRational; 4] = std::array::from_fn(|_| BigRational::zero());
        for i in 0..4 {
            if self.0[i].is_zero() {
                continue;
            }
            for j in 0..4 {
                if o.0[j].is_zero() {
                    continue;
                }
                let (k, m) = F4_MULT[i][j];
                out[k] += &self.0[i] * &o.0[j] * BigRational::from_integer(m.into());
            }
        }
        F4(out)
    }

    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|x| x.is_zero())
    }

    /// Integer components, panicking if any is non-integer.
    fn int_comps(&self) -> [BigInt; 4] {
        std::array::from_fn(|i| {
            assert!(
                self.0[i].is_integer(),
                "F4::sign/lower_bound needs integer components"
            );
            self.0[i].to_integer()
        })
    }

    /// Exact sign of an integer-component element via `isqrt` interval
    /// enclosures, refined until strict. Returns 0 only for the exact zero.
    pub fn sign(&self) -> i32 {
        let c = self.int_comps();
        if c.iter().all(|x| x.is_zero()) {
            return 0;
        }
        let mut p: u32 = 32;
        loop {
            let s = BigInt::one() << (p as usize);
            let s2 = &s * &s;
            let mut tot = &c[0] * &s;
            let mut err = BigInt::zero();
            for (x, d) in [(&c[1], 2i64), (&c[2], 3), (&c[3], 6)] {
                if !x.is_zero() {
                    let isq = (BigInt::from(d) * &s2).sqrt();
                    tot += x * &isq;
                    err += x.abs();
                }
            }
            if tot > err {
                return 1;
            }
            if tot < -&err {
                return -1;
            }
            p *= 2;
            assert!(p <= (1 << 22), "F4::sign refinement runaway (true zero?)");
        }
    }

    /// Certified rational lower bound for an integer-component element.
    pub fn lower_bound(&self, p: u32) -> BigRational {
        let c = self.int_comps();
        let s = BigInt::one() << (p as usize);
        let s2 = &s * &s;
        let mut tot = &c[0] * &s;
        for (x, d) in [(&c[1], 2i64), (&c[2], 3), (&c[3], 6)] {
            let r = (BigInt::from(d) * &s2).sqrt(); // r <= s*sqrt(d) <= r+1
            if *x >= BigInt::zero() {
                tot += x * &r;
            } else {
                tot += x * (&r + BigInt::one());
            }
        }
        BigRational::new(tot, s)
    }
}

/// A complex number with real and imaginary parts in `F4`.
#[derive(Clone, Debug, PartialEq)]
pub struct Cf4 {
    pub re: F4,
    pub im: F4,
}

impl Cf4 {
    pub fn zero() -> Cf4 {
        Cf4 {
            re: F4::zero(),
            im: F4::zero(),
        }
    }

    pub fn one() -> Cf4 {
        Cf4 {
            re: F4::int(1, 0, 0, 0),
            im: F4::zero(),
        }
    }

    pub fn new(re: F4, im: F4) -> Cf4 {
        Cf4 { re, im }
    }

    pub fn add(&self, o: &Cf4) -> Cf4 {
        Cf4 {
            re: self.re.add(&o.re),
            im: self.im.add(&o.im),
        }
    }

    pub fn mul(&self, o: &Cf4) -> Cf4 {
        // (ar + i ai)(br + i bi) = (ar br - ai bi) + i (ar bi + ai br)
        Cf4 {
            re: self.re.mul(&o.re).sub(&self.im.mul(&o.im)),
            im: self.re.mul(&o.im).add(&self.im.mul(&o.re)),
        }
    }

    pub fn conj(&self) -> Cf4 {
        Cf4 {
            re: self.re.clone(),
            im: self.im.neg(),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn f4_sqrt2_times_sqrt3_is_sqrt6() {
        assert_eq!(
            F4::int(0, 1, 0, 0).mul(&F4::int(0, 0, 1, 0)),
            F4::int(0, 0, 0, 1)
        );
    }

    #[test]
    fn f4_sqrt6_squared_is_six() {
        let s6 = F4::int(0, 0, 0, 1);
        assert_eq!(s6.mul(&s6), F4::int(6, 0, 0, 0));
    }

    #[test]
    fn f4_sqrt2_times_sqrt6_is_two_sqrt3() {
        assert_eq!(
            F4::int(0, 1, 0, 0).mul(&F4::int(0, 0, 0, 1)),
            F4::int(0, 0, 2, 0)
        );
    }

    #[test]
    fn f4_sign_cases() {
        assert_eq!(F4::int(0, 1, 0, 0).sign(), 1); // sqrt2 > 0
        assert_eq!(F4::int(4, -3, 0, 0).sign(), -1); // 4 - 3sqrt2 ~= -0.243
        assert_eq!(F4::int(3, -2, 0, 0).sign(), 1); // 3 - 2sqrt2 ~= 0.172
        assert_eq!(F4::int(0, 0, 0, 0).sign(), 0);
        assert_eq!(F4::int(-9, 0, 3, 0).sign(), -1); // -9 + 3sqrt3 ~= -3.8
    }

    #[test]
    fn cf4_i_squared_is_minus_one() {
        let i = Cf4::new(F4::zero(), F4::int(1, 0, 0, 0));
        assert_eq!(i.mul(&i), Cf4::new(F4::int(-1, 0, 0, 0), F4::zero()));
    }
}
