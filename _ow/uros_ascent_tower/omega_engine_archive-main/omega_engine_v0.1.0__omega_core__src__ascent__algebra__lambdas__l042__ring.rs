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
