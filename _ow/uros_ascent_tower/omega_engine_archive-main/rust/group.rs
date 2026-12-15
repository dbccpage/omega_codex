// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l041__group.rs bytes=1842 sha256=e706975a06970064c02dad61e35427ccbfeae2d1415e611c2a1b7195ebc0f6cd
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l041__group.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__group.rs bytes=1563 sha256=6e6026f05e7f0dd2b26f7f53e9eeada23b32e9fb753f30b8531b25ea81979a01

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__group.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__scalars__group.rs bytes=1341 sha256=4b3fc331c0882bca9a7d317f9776e2e435206faa1d86672620edebeb56e33067
// Exact mathematical Group struct.
// Defines Group traits and nothing else.

use std::fmt::Debug;

pub trait Group: Clone + PartialEq + Debug {
    fn identity() -> Self;
    fn op(&self, other: &Self) -> Self;
    fn inv(&self) -> Self;
}

pub fn index_of_subgroup(group_order: usize, subgroup_order: usize) -> Option<usize> {
    if subgroup_order == 0 || group_order % subgroup_order != 0 {
        None
    } else {
        Some(group_order / subgroup_order)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Dummy Z3 group for trait validation
    #[derive(Debug, Clone, PartialEq)]
    struct Z3(u8);

    impl Group for Z3 {
        fn identity() -> Self {
            Z3(0)
        }
        fn op(&self, other: &Self) -> Self {
            Z3((self.0 + other.0) % 3)
        }
        fn inv(&self) -> Self {
            Z3((3 - self.0) % 3)
        }
    }

    #[test]
    fn z3_is_group() {
        let a = Z3(2);
        let b = Z3(2);
        assert_eq!(a.op(&b), Z3(1));
        assert_eq!(a.op(&a.inv()), Z3::identity());
    }

    #[test]
    fn subgroup_index_is_defined_for_divisors() {
        assert_eq!(index_of_subgroup(12, 3), Some(4));
        assert_eq!(index_of_subgroup(12, 5), None);
        assert_eq!(index_of_subgroup(12, 0), None);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__scalars__group.rs
// --- begin source: omega_engine_v0/group.rs bytes=960 sha256=86bd0734c81d2e344ff97d5e9f37c85b53fad7710456d41cfc56ce5ee0275f66
//! --- yaml
//! title: group
//! file_name: group.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/group.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Group trait (monoid with inverses) and a couple of concrete instances.

pub trait Group: Sized + Clone {
    /// Identity element e
    fn id() -> Self;
    /// Group operation (⋅)
    fn op(self, other: Self) -> Self;
    /// Inverse (x⁻¹)
    fn inv(self) -> Self;
}

// Z under addition is a group; we use i32 and i64 for tests.
impl Group for i32 {
    #[inline] fn id() -> Self { 0 }
    #[inline] fn op(self, other: Self) -> Self { self + other }
    #[inline] fn inv(self) -> Self { -self }
}

impl Group for i64 {
    #[inline] fn id() -> Self { 0 }
    #[inline] fn op(self, other: Self) -> Self { self + other }
    #[inline] fn inv(self) -> Self { -self }
}
// --- end source: omega_engine_v0/group.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__group.rs bytes=24 sha256=d0b2860f66d9309994a047275c6bf9228e65c82f49ef28a2f52169d931613cf7
// Stub file: group.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__group.rs
