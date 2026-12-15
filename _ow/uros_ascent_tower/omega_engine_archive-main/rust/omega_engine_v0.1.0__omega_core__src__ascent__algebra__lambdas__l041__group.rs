//! # L041 — Group Theory
//! status: Coal
//! The symmetry axioms: closure, associativity, identity, inverse.
//! Tower: down → l020 (sets), up → l033 (Galois), l035 (Lie groups)

pub trait Group: Clone + PartialEq {
    fn identity() -> Self;
    fn mul(&self, other: &Self) -> Self;
    fn inv(&self) -> Self;
    fn order_of(&self) -> usize {
        let e = Self::identity();
        let mut x = self.clone();
        for n in 1..=1000 {
            if x == e {
                return n;
            }
            x = x.mul(self);
        }
        usize::MAX
    }
}

/// ℤ/nℤ — the cyclic group of order n.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Zn {
    pub val: u64,
    pub n: u64,
}

impl Zn {
    pub fn new(val: u64, n: u64) -> Self {
        Self { val: val % n, n }
    }
    pub fn mul(&self, other: &Self) -> Self {
        Zn::new((self.val + other.val) % self.n, self.n)
    }
    pub fn inv(&self) -> Self {
        Zn::new((self.n - self.val) % self.n, self.n)
    }
    pub fn identity(n: u64) -> Self {
        Zn::new(0, n)
    }
    pub fn is_generator(&self) -> bool {
        let mut x = self.clone();
        let e = Self::identity(self.n);
        for _ in 1..self.n {
            if x == e {
                return false;
            }
            x = x.mul(self);
        }
        true
    }
}

/// Lagrange's theorem: |H| divides |G|.
pub fn lagrange_divides(group_order: u64, subgroup_order: u64) -> bool {
    group_order % subgroup_order == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_zn_order() {
        let g = Zn::new(1, 5); // generator of ℤ/5ℤ
        assert!(g.is_generator());
    }
    #[test]
    fn test_lagrange() {
        assert!(lagrange_divides(12, 4));
    }
}
