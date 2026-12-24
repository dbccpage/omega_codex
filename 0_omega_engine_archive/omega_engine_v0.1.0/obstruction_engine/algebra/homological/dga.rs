// Differential Graded Algebra — Layer 3 of the algebra tower.
//
// A DGA is a chain complex with a compatible multiplication
// satisfying the graded Leibniz rule.

use super::chain_complex::ChainComplex;
use crate::obstruction_engine::algebra::linear::module::{Graded, Module};
use crate::obstruction_engine::algebra::scalars::ring::Ring;

// ============================================================================
// DegreeParity: safe extraction of sign from degree
// ============================================================================

/// Extracts parity information from a degree type without unsafe coercion.
pub trait DegreeParity {
    /// Returns true if the degree is odd.
    fn is_odd_degree(&self) -> bool;
}

impl DegreeParity for i32 {
    fn is_odd_degree(&self) -> bool {
        self % 2 != 0
    }
}

impl DegreeParity for i64 {
    fn is_odd_degree(&self) -> bool {
        self % 2 != 0
    }
}

impl DegreeParity for usize {
    fn is_odd_degree(&self) -> bool {
        self % 2 != 0
    }
}

// ============================================================================
// DGA: Chain Complex + Product + Leibniz
// ============================================================================

/// A differential graded algebra over a ring R.
///
/// Laws:
///   1. d² = 0 (inherited from ChainComplex)
///   2. Graded Leibniz: d(a·b) = d(a)·b + (-1)^{|a|} a·d(b)
///   3. Unit: product(unit, x) == x == product(x, unit)
pub trait DGA<R: Ring>: ChainComplex<R>
where
    <Self::Element as Graded>::Degree: DegreeParity,
{
    fn product(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;

    /// Unit element of the algebra.
    fn unit(&self) -> Self::Element;

    /// Compute (-1)^{|a|} for the Koszul sign in graded Leibniz.
    fn koszul_sign(&self, a: &Self::Element) -> R {
        if a.degree().is_odd_degree() {
            R::one().neg()
        } else {
            R::one()
        }
    }

    /// Law witness: graded Leibniz rule.
    /// d(a·b) = d(a)·b + (-1)^{|a|} a·d(b)
    fn check_leibniz(&self, a: &Self::Element, b: &Self::Element) -> bool {
        let lhs = self.differential(&self.product(a, b));

        let da_b = self.product(&self.differential(a), b);
        let sign = self.koszul_sign(a);
        let a_db = self.product(a, &self.differential(b)).scale(&sign);
        let rhs = da_b.add_mod(&a_db);

        lhs == rhs
    }

    /// Law witness: unit respects the product.
    /// product(unit, x) == x == product(x, unit)
    fn check_unit(&self, x: &Self::Element) -> bool {
        let u = self.unit();
        self.product(&u, x) == *x && self.product(x, &u) == *x
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── Mock element ────────────────────────────────────────────

    #[derive(Clone, Debug, PartialEq)]
    struct MockElement {
        value: i64,
        deg: i32,
    }

    impl Module<i64> for MockElement {
        fn zero_module() -> Self {
            MockElement { value: 0, deg: 0 }
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            MockElement {
                value: self.value + rhs.value,
                deg: self.deg,
            }
        }
        fn neg_mod(&self) -> Self {
            MockElement {
                value: -self.value,
                deg: self.deg,
            }
        }
        fn scale(&self, r: &i64) -> Self {
            MockElement {
                value: self.value * r,
                deg: self.deg,
            }
        }
    }

    impl Graded for MockElement {
        type Degree = i32;
        fn degree(&self) -> i32 {
            self.deg
        }
    }

    // ── Valid DGA (d=0 everywhere, product = value multiplication) ──

    struct ValidDGA;

    impl ChainComplex<i64> for ValidDGA {
        type Element = MockElement;
        fn differential(&self, x: &MockElement) -> MockElement {
            MockElement {
                value: 0,
                deg: x.deg + 1,
            }
        }
    }

    impl DGA<i64> for ValidDGA {
        fn product(&self, a: &MockElement, b: &MockElement) -> MockElement {
            MockElement {
                value: a.value * b.value,
                deg: a.deg + b.deg,
            }
        }
        fn unit(&self) -> MockElement {
            MockElement { value: 1, deg: 0 }
        }
    }

    // ── Broken DGA (Leibniz rule violated) ──────────────────────

    struct BrokenDGA;

    impl ChainComplex<i64> for BrokenDGA {
        type Element = MockElement;
        fn differential(&self, x: &MockElement) -> MockElement {
            // Non-trivial differential that doesn't respect Leibniz
            MockElement {
                value: x.value + 1,
                deg: x.deg - 1,
            }
        }
    }

    impl DGA<i64> for BrokenDGA {
        fn product(&self, a: &MockElement, b: &MockElement) -> MockElement {
            // Simple product that won't satisfy Leibniz with the differential above
            MockElement {
                value: a.value + b.value,
                deg: a.deg + b.deg,
            }
        }
        fn unit(&self) -> MockElement {
            MockElement { value: 0, deg: 0 }
        }
    }

    // ── Tests ───────────────────────────────────────────────────

    #[test]
    fn leibniz_even_degree_sign_is_positive() {
        let dga = ValidDGA;
        let a = MockElement { value: 3, deg: 2 };
        assert_eq!(dga.koszul_sign(&a), 1i64);
    }

    #[test]
    fn leibniz_odd_degree_sign_is_negative() {
        let dga = ValidDGA;
        let a = MockElement { value: 3, deg: 3 };
        assert_eq!(dga.koszul_sign(&a), -1i64);
    }

    #[test]
    fn dga_check_leibniz_true_for_valid_mock() {
        let dga = ValidDGA;
        let a = MockElement { value: 2, deg: 1 };
        let b = MockElement { value: 3, deg: 2 };
        assert!(dga.check_leibniz(&a, &b));
    }

    #[test]
    fn dga_check_leibniz_false_for_broken_mock() {
        let dga = BrokenDGA;
        let a = MockElement { value: 2, deg: 1 };
        let b = MockElement { value: 3, deg: 2 };
        assert!(!dga.check_leibniz(&a, &b));
    }

    #[test]
    fn dga_unit_respects_product() {
        let dga = ValidDGA;
        let x = MockElement { value: 7, deg: 3 };
        assert!(dga.check_unit(&x));
    }
}
