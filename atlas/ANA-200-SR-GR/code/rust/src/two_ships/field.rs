//! `Q(√2)` and `Q(√2, i)`, exact.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};

pub type R = BigRational;

pub fn rat(n: i64, d: i64) -> R {
    R::new(BigInt::from(n), BigInt::from(d))
}

/// `a + b√2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Surd {
    pub a: R,
    pub b: R,
}

impl Surd {
    pub fn new(a: R, b: R) -> Surd {
        Surd { a, b }
    }
    pub fn int(n: i64) -> Surd {
        Surd::from(rat(n, 1))
    }
    pub fn root2(n: i64, d: i64) -> Surd {
        Surd { a: R::zero(), b: rat(n, d) }
    }
    pub fn zero() -> Surd {
        Surd::int(0)
    }
    pub fn one() -> Surd {
        Surd::int(1)
    }
    pub fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }
    pub fn scale(&self, q: &R) -> Surd {
        Surd { a: &self.a * q, b: &self.b * q }
    }
    pub fn inv(&self) -> Option<Surd> {
        let n = &self.a * &self.a - rat(2, 1) * &self.b * &self.b;
        if n.is_zero() {
            return None; // √2 is irrational, so this happens only at zero
        }
        Some(Surd { a: &self.a / &n, b: -(&self.b / &n) })
    }
    /// Sign of the real number `a + b√2`.
    pub fn sign(&self) -> Ordering {
        let (sa, sb) = (self.a.cmp(&R::zero()), self.b.cmp(&R::zero()));
        if sa == sb || sb == Ordering::Equal {
            return sa;
        }
        if sa == Ordering::Equal {
            return sb;
        }
        let (a2, b2) = (&self.a * &self.a, rat(2, 1) * &self.b * &self.b);
        if a2 > b2 {
            sa
        } else {
            sb
        }
    }
    pub fn abs(&self) -> Surd {
        if self.sign() == Ordering::Less {
            -self
        } else {
            self.clone()
        }
    }
}
impl From<R> for Surd {
    fn from(a: R) -> Surd {
        Surd { a, b: R::zero() }
    }
}
impl PartialOrd for Surd {
    fn partial_cmp(&self, o: &Surd) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Surd {
    fn cmp(&self, o: &Surd) -> Ordering {
        (self - o).sign()
    }
}
impl<'a> Add<&'a Surd> for &'a Surd {
    type Output = Surd;
    fn add(self, o: &Surd) -> Surd {
        Surd { a: &self.a + &o.a, b: &self.b + &o.b }
    }
}
impl<'a> Sub<&'a Surd> for &'a Surd {
    type Output = Surd;
    fn sub(self, o: &Surd) -> Surd {
        Surd { a: &self.a - &o.a, b: &self.b - &o.b }
    }
}
impl<'a> Mul<&'a Surd> for &'a Surd {
    type Output = Surd;
    fn mul(self, o: &Surd) -> Surd {
        Surd {
            a: &self.a * &o.a + rat(2, 1) * &self.b * &o.b,
            b: &self.a * &o.b + &self.b * &o.a,
        }
    }
}
impl Neg for &Surd {
    type Output = Surd;
    fn neg(self) -> Surd {
        Surd { a: -&self.a, b: -&self.b }
    }
}

/// `re + i·im` over `Q(√2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cx {
    pub re: Surd,
    pub im: Surd,
}

impl Cx {
    pub fn new(re: Surd, im: Surd) -> Cx {
        Cx { re, im }
    }
    pub fn real(re: Surd) -> Cx {
        Cx { re, im: Surd::zero() }
    }
    pub fn int(n: i64) -> Cx {
        Cx::real(Surd::int(n))
    }
    pub fn i() -> Cx {
        Cx { re: Surd::zero(), im: Surd::one() }
    }
    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
    pub fn conj(&self) -> Cx {
        Cx { re: self.re.clone(), im: -&self.im }
    }
    pub fn norm2(&self) -> Surd {
        &(&self.re * &self.re) + &(&self.im * &self.im)
    }
    pub fn scale(&self, q: &R) -> Cx {
        Cx { re: self.re.scale(q), im: self.im.scale(q) }
    }
    pub fn inv(&self) -> Option<Cx> {
        let n = self.norm2().inv()?;
        Some(Cx { re: &self.re * &n, im: -&(&self.im * &n) })
    }
    /// `e^{iπt}` when `4t` is an integer; otherwise the value leaves `Q(√2, i)`
    /// and the call returns `None`.
    pub fn phase_pi(t: &R) -> Option<Cx> {
        let e = t * rat(4, 1);
        if !e.is_integer() {
            return None;
        }
        let k = ((e.to_integer() % 8i64) + 8i64) % 8i64;
        let h = |s: i64| Surd::root2(s, 2);
        let (z, o) = (Surd::zero(), Surd::one());
        let m = |s: &Surd| -s;
        let k: u32 = u32::try_from(k).expect("in 0..8");
        Some(match k {
            0 => Cx::new(o, z),
            1 => Cx::new(h(1), h(1)),
            2 => Cx::new(z, o),
            3 => Cx::new(h(-1), h(1)),
            4 => Cx::new(m(&o), z),
            5 => Cx::new(h(-1), h(-1)),
            6 => Cx::new(z, m(&o)),
            _ => Cx::new(h(1), h(-1)),
        })
    }
    /// Rational point of the unit circle: `e^{iθ}` with `tan(θ/2) = t`.
    pub fn unit(t: &R) -> Cx {
        let d = R::one() + t * t;
        Cx::new(
            Surd::from((R::one() - t * t) / &d),
            Surd::from(rat(2, 1) * t / &d),
        )
    }
    pub fn is_unit(&self) -> bool {
        self.norm2() == Surd::one()
    }
    pub fn powi(&self, n: i32) -> Cx {
        let base = if n < 0 { self.inv().expect("nonzero base") } else { self.clone() };
        (0..n.unsigned_abs()).fold(Cx::int(1), |acc, _| &acc * &base)
    }
}
impl<'a> Add<&'a Cx> for &'a Cx {
    type Output = Cx;
    fn add(self, o: &Cx) -> Cx {
        Cx { re: &self.re + &o.re, im: &self.im + &o.im }
    }
}
impl<'a> Sub<&'a Cx> for &'a Cx {
    type Output = Cx;
    fn sub(self, o: &Cx) -> Cx {
        Cx { re: &self.re - &o.re, im: &self.im - &o.im }
    }
}
impl<'a> Mul<&'a Cx> for &'a Cx {
    type Output = Cx;
    fn mul(self, o: &Cx) -> Cx {
        Cx {
            re: &(&self.re * &o.re) - &(&self.im * &o.im),
            im: &(&self.re * &o.im) + &(&self.im * &o.re),
        }
    }
}

/// `|q|` for rationals, re-exported for callers that do not import `Signed`.
pub fn abs(q: &R) -> R {
    q.abs()
}
