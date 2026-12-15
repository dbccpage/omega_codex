// Limit Constructions — Layer 4 of the algebra tower.
//
// Generic categorical limit constructions (product, equalizer, pullback)
// parameterized by a Category trait.

use super::category::Category;

/// Errors for categorical constructions.
#[derive(Debug, Clone, PartialEq)]
pub enum LimitError {
    BoundaryMismatch,
    NotComposable,
    NoLimitExists,
}

/// A product in category C: given objects A, B, produces
/// (A×B, π₁: A×B → A, π₂: A×B → B).
pub trait HasProducts: Category {
    fn product(
        &self,
        a: &Self::Ob,
        b: &Self::Ob,
    ) -> Result<(Self::Ob, Self::Mor, Self::Mor), LimitError>;
}

/// An equalizer in category C: given f,g: A → B,
/// produces (E, e: E → A) such that f∘e = g∘e.
pub trait HasEqualizers: Category {
    fn equalizer(&self, f: &Self::Mor, g: &Self::Mor) -> Result<(Self::Ob, Self::Mor), LimitError>;
}

/// A pullback in category C: given f: A → C, g: B → C,
/// produces (P, p₁: P → A, p₂: P → B) such that f∘p₁ = g∘p₂.
pub trait HasPullbacks: Category {
    fn pullback(
        &self,
        f: &Self::Mor,
        g: &Self::Mor,
    ) -> Result<(Self::Ob, Self::Mor, Self::Mor), LimitError>;
}

#[cfg(test)]
mod tests {
    use super::super::category::{DiscreteCategory, DiscreteMor};
    use super::*;

    // In a discrete category, products and pullbacks are trivial:
    // A×B only exists if A = B, and produces A with identity projections.
    impl HasProducts for DiscreteCategory<i32> {
        fn product(
            &self,
            a: &i32,
            b: &i32,
        ) -> Result<(i32, DiscreteMor<i32>, DiscreteMor<i32>), LimitError> {
            if a != b {
                return Err(LimitError::NoLimitExists);
            }
            Ok((*a, self.id(a), self.id(a)))
        }
    }

    impl HasPullbacks for DiscreteCategory<i32> {
        fn pullback(
            &self,
            f: &DiscreteMor<i32>,
            g: &DiscreteMor<i32>,
        ) -> Result<(i32, DiscreteMor<i32>, DiscreteMor<i32>), LimitError> {
            if f.object != g.object {
                return Err(LimitError::BoundaryMismatch);
            }
            Ok((f.object, self.id(&f.object), self.id(&f.object)))
        }
    }

    #[test]
    fn product_returns_expected_result_for_equal_objects() {
        let cat = DiscreteCategory::<i32>::new();
        let (p, pi1, pi2) = cat.product(&5, &5).unwrap();
        assert_eq!(p, 5);
        assert_eq!(pi1.object, 5);
        assert_eq!(pi2.object, 5);
    }

    #[test]
    fn product_errors_for_different_objects() {
        let cat = DiscreteCategory::<i32>::new();
        assert_eq!(cat.product(&1, &2), Err(LimitError::NoLimitExists));
    }

    #[test]
    fn pullback_returns_expected_result() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&3);
        let g = cat.id(&3);
        let (p, p1, p2) = cat.pullback(&f, &g).unwrap();
        assert_eq!(p, 3);
        assert_eq!(p1.object, 3);
        assert_eq!(p2.object, 3);
    }

    #[test]
    fn pullback_errors_on_boundary_mismatch() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&1);
        let g = cat.id(&2);
        assert_eq!(cat.pullback(&f, &g), Err(LimitError::BoundaryMismatch));
    }
}
