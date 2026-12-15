// Frame — Layer 4 of the algebra tower.
//
// A frame is a complete Heyting algebra: a lattice with arbitrary joins
// where binary meet distributes over arbitrary joins.
// Frames are the algebra of open sets in a locale.

use super::heyting::{HeytingAlgebra, Lattice};

// ============================================================================
// Frame
// ============================================================================

/// A frame (= complete Heyting algebra).
///
/// Laws:
///   1. arbitrary_join of empty set = bot
///   2. arbitrary_join of singleton {a} = a
///   3. meet distributes over arbitrary joins:
///      a ∧ ⋁S = ⋁{ a ∧ s | s ∈ S }
pub trait Frame: HeytingAlgebra {
    /// Join of an arbitrary finite collection of elements.
    fn arbitrary_join(elements: &[Self]) -> Self;

    /// Law witness: meet distributes over arbitrary joins.
    fn check_meet_distributes_over_join(&self, elements: &[Self]) -> bool
    where
        Self: PartialEq,
    {
        let join_s = Self::arbitrary_join(elements);
        let lhs = self.meet(&join_s);
        let meets: Vec<Self> = elements.iter().map(|s| self.meet(s)).collect();
        let rhs = Self::arbitrary_join(&meets);
        lhs == rhs
    }
}

// ============================================================================
// Concrete: Heyting as Frame
// ============================================================================

use super::heyting::Heyting;

impl Frame for Heyting {
    fn arbitrary_join(elements: &[Self]) -> Self {
        elements
            .iter()
            .copied()
            .fold(Heyting::Bot, |acc, x| acc.join(&x))
    }
}

#[cfg(test)]
mod tests {
    use super::super::heyting::Lattice;
    use super::*;

    #[test]
    fn arbitrary_join_of_empty_is_bot() {
        assert_eq!(Heyting::arbitrary_join(&[]), Heyting::Bot);
    }

    #[test]
    fn arbitrary_join_of_singleton_is_element() {
        assert_eq!(Heyting::arbitrary_join(&[Heyting::Coal]), Heyting::Coal);
    }

    #[test]
    fn arbitrary_join_of_all_is_top() {
        let all = vec![
            Heyting::Bot,
            Heyting::Goo,
            Heyting::Coal,
            Heyting::Solid,
            Heyting::Diamond,
        ];
        assert_eq!(Heyting::arbitrary_join(&all), Heyting::Diamond);
    }

    #[test]
    fn meet_distributes_over_arbitrary_join() {
        let a = Heyting::Coal;
        let elements = vec![Heyting::Goo, Heyting::Solid, Heyting::Diamond];
        assert!(a.check_meet_distributes_over_join(&elements));
    }

    #[test]
    fn meet_distributes_exhaustive() {
        let all = [
            Heyting::Bot,
            Heyting::Goo,
            Heyting::Coal,
            Heyting::Solid,
            Heyting::Diamond,
        ];
        all.iter().for_each(|a| {
            assert!(a.check_meet_distributes_over_join(&all));
        });
    }
}
