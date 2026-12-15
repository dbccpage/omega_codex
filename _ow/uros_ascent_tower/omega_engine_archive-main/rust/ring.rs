// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__scalars__ring.rs bytes=3526 sha256=64a7886d872d7f6af800b06d25baf3955ef4d73348d171c06127b59dd205ffa9
use std::fmt;

// ============================================================================
// Semiring: additive commutative monoid + multiplicative monoid + distributivity
// ============================================================================

pub trait Semiring: Clone + PartialEq + fmt::Debug {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, rhs: &Self) -> Self;
    fn mul(&self, rhs: &Self) -> Self;
    fn is_zero(&self) -> bool;
}

// ============================================================================
// Ring: Semiring + additive inverse
// ============================================================================

pub trait Ring: Semiring {
    fn neg(&self) -> Self;

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }
}

// ============================================================================
// Field: Ring + multiplicative inverse (for nonzero elements)
// ============================================================================

pub trait Field: Ring {
    /// Multiplicative inverse. Returns None if zero or non-invertible.
    fn try_inv(&self) -> Option<Self>;

    fn try_div(&self, other: &Self) -> Option<Self> {
        let inv = other.try_inv()?;
        Some(self.mul(&inv))
    }
}

// ============================================================================
// Epistemic/Safety Markers
// ============================================================================

/// Marker trait for mathematically exact rings (e.g. GF(2), Rationals, bounded integers).
/// Equality must mean mathematical equality. No floating point tolerance.
pub trait ExactRing: Ring {}

/// Marker trait for analytic rings (e.g. f64, C64).
/// Real-world physics, but mathematically unsafe for exact homological proofs.
pub trait AnalyticRing: Ring {
    fn tolerance() -> f64;
    fn approx_eq(&self, other: &Self) -> bool;
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A dummy exact field Z5 for testing the trait bounds and defaults.
    #[derive(Debug, Clone, PartialEq)]
    struct Z5(u8);

    impl Semiring for Z5 {
        fn zero() -> Self {
            Z5(0)
        }
        fn one() -> Self {
            Z5(1)
        }
        fn add(&self, rhs: &Self) -> Self {
            Z5((self.0 + rhs.0) % 5)
        }
        fn mul(&self, rhs: &Self) -> Self {
            Z5((self.0 * rhs.0) % 5)
        }
        fn is_zero(&self) -> bool {
            self.0 == 0
        }
    }

    impl Ring for Z5 {
        fn neg(&self) -> Self {
            Z5((5 - self.0) % 5)
        }
    }

    impl Field for Z5 {
        fn try_inv(&self) -> Option<Self> {
            match self.0 {
                1 => Some(Z5(1)),
                2 => Some(Z5(3)),
                3 => Some(Z5(2)),
                4 => Some(Z5(4)),
                _ => None,
            }
        }
    }

    impl ExactRing for Z5 {}

    #[test]
    fn z5_is_exact_field() {
        let a = Z5(2);
        let b = Z5(4);

        let sum = a.add(&b); // 2 + 4 = 1 mod 5
        assert_eq!(sum, Z5(1));

        let diff = a.sub(&b); // 2 - 4 = 3 mod 5
        assert_eq!(diff, Z5(3));

        let inv = a.try_inv().unwrap(); // 2^-1 = 3
        assert_eq!(inv, Z5(3));

        let div = a.try_div(&b).unwrap(); // 2 / 4 = 2 * 4 = 3
        assert_eq!(div, Z5(3));

        assert!(Z5::zero().try_inv().is_none());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__scalars__ring.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l042__ring.rs bytes=2013 sha256=5e288fca75d875331fe449e14bf1e106fdcef18b8900b029f0a7512069b94341
//! # L042 — Ring Theory
//! status: Coal
//! Rings: addition + multiplication, where multiplication distributes over addition.
//! Tower: down → l041 (groups), up → l034 (commutative rings), l043 (modules)

pub trait Ring: Clone + PartialEq {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, other: &Self) -> Self;
    fn mul(&self, other: &Self) -> Self;
    fn neg(&self) -> Self;
    fn is_zero(&self) -> bool {
        *self == Self::zero()
    }
}

/// Matrix ring M_n(f64) — the canonical non-commutative ring example.
#[derive(Debug, Clone, PartialEq)]
pub struct MatRing {
    pub data: Vec<Vec<f64>>,
    pub n: usize,
}

impl MatRing {
    pub fn zero(n: usize) -> Self {
        Self {
            data: vec![vec![0.0; n]; n],
            n,
        }
    }
    pub fn identity(n: usize) -> Self {
        let mut d = vec![vec![0.0; n]; n];
        for i in 0..n {
            d[i][i] = 1.0;
        }
        Self { data: d, n }
    }
    pub fn mul(&self, other: &Self) -> Self {
        let n = self.n;
        let mut r = Self::zero(n);
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    r.data[i][j] += self.data[i][k] * other.data[k][j];
                }
            }
        }
        r
    }
    pub fn commutator(&self, other: &Self) -> Self {
        // [A,B] = AB - BA; zero iff commute
        let ab = self.mul(other);
        let ba = other.mul(self);
        let mut r = Self::zero(self.n);
        for i in 0..self.n {
            for j in 0..self.n {
                r.data[i][j] = ab.data[i][j] - ba.data[i][j];
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_identity_mul() {
        let i = MatRing::identity(2);
        let a = MatRing {
            data: vec![vec![1.0, 2.0], vec![3.0, 4.0]],
            n: 2,
        };
        assert_eq!(i.mul(&a), a);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l042__ring.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ring.rs bytes=1676 sha256=f8c80c386475a5661da91eaba1390145aaa849b9cb56a8dbb45921edc9cfc781

pub trait Ring: Clone + PartialEq {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, other: &Self) -> Self;
    fn mul(&self, other: &Self) -> Self;
    fn neg(&self) -> Self;
    fn is_zero(&self) -> bool {
        *self == Self::zero()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct MatRing {
    pub data: Vec<Vec<f64>>,
    pub n: usize,
}

impl MatRing {
    pub fn zero(n: usize) -> Self {
        Self {
            data: vec![vec![0.0; n]; n],
            n,
        }
    }
    pub fn identity(n: usize) -> Self {
        let mut d = vec![vec![0.0; n]; n];
        for i in 0..n {
            d[i][i] = 1.0;
        }
        Self { data: d, n }
    }
    pub fn mul(&self, other: &Self) -> Self {
        let n = self.n;
        let mut r = Self::zero(n);
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    r.data[i][j] += self.data[i][k] * other.data[k][j];
                }
            }
        }
        r
    }
    pub fn commutator(&self, other: &Self) -> Self {
        let ab = self.mul(other);
        let ba = other.mul(self);
        let mut r = Self::zero(self.n);
        for i in 0..self.n {
            for j in 0..self.n {
                r.data[i][j] = ab.data[i][j] - ba.data[i][j];
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_identity_mul() {
        let i = MatRing::identity(2);
        let a = MatRing {
            data: vec![vec![1.0, 2.0], vec![3.0, 4.0]],
            n: 2,
        };
        assert_eq!(i.mul(&a), a);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ring.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__ring.rs bytes=23 sha256=611ee9f84332b90df3d820f1268470a863516d3c43b85d676333c345cd7c3865
// Stub file: ring.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__ring.rs
