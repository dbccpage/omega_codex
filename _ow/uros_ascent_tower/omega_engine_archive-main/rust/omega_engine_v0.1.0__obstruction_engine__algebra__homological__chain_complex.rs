// Chain Complex — Layer 3 of the algebra tower.
//
// A chain complex is a sequence of modules connected by differentials
// satisfying d² = 0. This is the foundation of homological algebra.

use crate::obstruction_engine::algebra::linear::module::{Graded, Module};
use crate::obstruction_engine::algebra::scalars::ring::Ring;

// ============================================================================
// Chain Complex
// ============================================================================

/// A chain complex over a ring R.
///
/// Law: d(d(x)) must be zero for all elements x.
pub trait ChainComplex<R: Ring> {
    type Element: Module<R> + Graded;

    /// The differential: d: C_n → C_{n-1}.
    fn differential(&self, x: &Self::Element) -> Self::Element;

    /// Law witness: d² = 0.
    fn check_d_squared_zero(&self, x: &Self::Element) -> bool {
        self.differential(&self.differential(x)).is_zero_mod()
    }
}

/// A cochain complex (differential increases degree).
pub trait CochainComplex<R: Ring> {
    type Element: Module<R> + Graded;

    /// The coboundary: δ: C^n → C^{n+1}.
    fn coboundary(&self, x: &Self::Element) -> Self::Element;

    /// Law witness: δ² = 0.
    fn check_delta_squared_zero(&self, x: &Self::Element) -> bool {
        self.coboundary(&self.coboundary(x)).is_zero_mod()
    }
}

// ============================================================================
// Homology / Cohomology class types (opaque wrappers)
// ============================================================================

/// A homology class: an element of ker(d) / im(d).
#[derive(Debug, Clone, PartialEq)]
pub struct HomologyClass<E> {
    pub representative: E,
    pub degree: i32,
}

/// A cohomology class: an element of ker(δ) / im(δ).
#[derive(Debug, Clone, PartialEq)]
pub struct CohomologyClass<E> {
    pub representative: E,
    pub degree: i32,
}

#[cfg(test)]
mod tests {
    use super::*;

    // Trivial chain complex: d = 0 everywhere
    #[derive(Clone)]
    struct TrivialComplex;

    #[derive(Clone, Debug, PartialEq)]
    struct TrivialElement {
        value: i64,
        deg: i32,
    }

    impl Module<i64> for TrivialElement {
        fn zero_module() -> Self {
            TrivialElement { value: 0, deg: 0 }
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            TrivialElement {
                value: self.value + rhs.value,
                deg: self.deg,
            }
        }
        fn neg_mod(&self) -> Self {
            TrivialElement {
                value: -self.value,
                deg: self.deg,
            }
        }
        fn scale(&self, r: &i64) -> Self {
            TrivialElement {
                value: self.value * r,
                deg: self.deg,
            }
        }
    }

    impl Graded for TrivialElement {
        type Degree = i32;
        fn degree(&self) -> i32 {
            self.deg
        }
    }

    impl ChainComplex<i64> for TrivialComplex {
        type Element = TrivialElement;
        fn differential(&self, _x: &Self::Element) -> Self::Element {
            TrivialElement::zero_module()
        }
    }

    // Broken chain complex: d² ≠ 0
    struct BrokenComplex;

    impl ChainComplex<i64> for BrokenComplex {
        type Element = TrivialElement;
        fn differential(&self, x: &Self::Element) -> Self::Element {
            // d(x) = x itself, so d²(x) = d(x) = x ≠ 0 for nonzero x
            x.clone()
        }
    }

    #[test]
    fn trivial_complex_d_squared_zero() {
        let cx = TrivialComplex;
        let x = TrivialElement { value: 42, deg: 2 };
        assert!(cx.check_d_squared_zero(&x));
    }

    #[test]
    fn trivial_complex_differential_is_zero() {
        let cx = TrivialComplex;
        let x = TrivialElement { value: 7, deg: 1 };
        assert!(cx.differential(&x).is_zero_mod());
    }

    #[test]
    fn check_d_squared_zero_false_for_broken_complex() {
        let cx = BrokenComplex;
        let x = TrivialElement { value: 5, deg: 1 };
        assert!(!cx.check_d_squared_zero(&x));
    }

    #[test]
    fn homology_class_clone_and_eq_roundtrip() {
        let cls = HomologyClass {
            representative: TrivialElement { value: 5, deg: 1 },
            degree: 1,
        };
        let cls2 = cls.clone();
        assert_eq!(cls, cls2);
    }

    #[test]
    fn cohomology_class_clone_and_eq_roundtrip() {
        let cls = CohomologyClass {
            representative: TrivialElement { value: 3, deg: 2 },
            degree: 2,
        };
        let cls2 = cls.clone();
        assert_eq!(cls, cls2);
    }
}
