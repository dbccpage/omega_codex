// Fibred Category — Layer 4 of the algebra tower.
//
// Foundation for indexed categories, stacks, and variable sets.
// A fibred category is a functor p: E → B with Cartesian liftings.

use super::category::Category;

// ============================================================================
// FibredCategory
// ============================================================================

/// A fibred category: p: E → B with Cartesian liftings.
///
/// For every morphism f: a → b in B and object y in E with p(y) = b,
/// there exists a Cartesian morphism f̃: x → y in E with p(f̃) = f.
pub trait FibredCategory {
    type Base: Category;
    type Total: Category;

    /// Projection functor on objects.
    fn project_ob(&self, e: &<Self::Total as Category>::Ob) -> <Self::Base as Category>::Ob;

    /// Projection functor on morphisms.
    fn project_mor(&self, f: &<Self::Total as Category>::Mor) -> <Self::Base as Category>::Mor;

    /// Attempt a Cartesian lifting of f: a → b along y with p(y) = b.
    fn cartesian_lift(
        &self,
        f: &<Self::Base as Category>::Mor,
        y: &<Self::Total as Category>::Ob,
    ) -> Option<<Self::Total as Category>::Mor>;
}

#[cfg(test)]
mod tests {
    use super::super::category::{DiscreteCategory, DiscreteMor};
    use super::*;

    // Trivial fibration: E = B = Discrete<i32>, p = identity
    struct TrivialFibration;

    impl FibredCategory for TrivialFibration {
        type Base = DiscreteCategory<i32>;
        type Total = DiscreteCategory<i32>;

        fn project_ob(&self, e: &i32) -> i32 {
            *e
        }
        fn project_mor(&self, f: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            f.clone()
        }
        fn cartesian_lift(&self, f: &DiscreteMor<i32>, y: &i32) -> Option<DiscreteMor<i32>> {
            (f.object == *y).then(|| DiscreteMor { object: *y })
        }
    }

    #[test]
    fn trivial_fibration_projection_is_identity() {
        let fib = TrivialFibration;
        assert_eq!(fib.project_ob(&42), 42);
    }

    #[test]
    fn trivial_fibration_lift_succeeds_when_matching() {
        let fib = TrivialFibration;
        let f = DiscreteMor { object: 5 };
        assert!(fib.cartesian_lift(&f, &5).is_some());
    }

    #[test]
    fn trivial_fibration_lift_fails_when_mismatched() {
        let fib = TrivialFibration;
        let f = DiscreteMor { object: 5 };
        assert!(fib.cartesian_lift(&f, &3).is_none());
    }
}
