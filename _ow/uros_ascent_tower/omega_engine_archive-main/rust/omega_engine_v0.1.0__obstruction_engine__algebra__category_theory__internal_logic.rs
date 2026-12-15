// Internal Logic — Layer 4 of the algebra tower.
//
// Algebraic skeleton of an elementary topos: a category equipped
// with a truth-value object Ω that forms a Heyting algebra.
// Allows reasoning about subobject classifiers and internal propositions.

use super::heyting::{HeytingAlgebra, Lattice};

// ============================================================================
// HasInternalLogic
// ============================================================================

/// The algebraic signature of a category with internal logic.
///
/// This is the minimal data needed to express "truth" internally:
/// a Heyting algebra of truth values and a notion of membership.
pub trait HasInternalLogic {
    /// The truth-value object — must form a Heyting algebra.
    type Truth: HeytingAlgebra + Clone + PartialEq + std::fmt::Debug;

    /// Conjunction in the internal logic.
    fn and(a: &Self::Truth, b: &Self::Truth) -> Self::Truth {
        a.meet(b)
    }

    /// Disjunction in the internal logic.
    fn or(a: &Self::Truth, b: &Self::Truth) -> Self::Truth {
        a.join(b)
    }

    /// Implication in the internal logic.
    fn implies(a: &Self::Truth, b: &Self::Truth) -> Self::Truth {
        a.implies(b)
    }

    /// Internal truth.
    fn truth() -> Self::Truth {
        Self::Truth::top()
    }

    /// Internal falsity.
    fn falsity() -> Self::Truth {
        Self::Truth::bot()
    }
}

// ============================================================================
// Concrete: Omega verdict logic as internal logic
// ============================================================================

use super::heyting::Heyting;

struct OmegaLogic;

impl HasInternalLogic for OmegaLogic {
    type Truth = Heyting;
}

#[cfg(test)]
mod tests {
    use super::super::heyting::Lattice;
    use super::*;

    #[test]
    fn truth_is_diamond() {
        assert_eq!(OmegaLogic::truth(), Heyting::Diamond);
    }

    #[test]
    fn falsity_is_bot() {
        assert_eq!(OmegaLogic::falsity(), Heyting::Bot);
    }

    #[test]
    fn and_is_meet() {
        assert_eq!(
            OmegaLogic::and(&Heyting::Coal, &Heyting::Solid),
            Heyting::Coal.meet(&Heyting::Solid)
        );
    }

    #[test]
    fn or_is_join() {
        assert_eq!(
            OmegaLogic::or(&Heyting::Bot, &Heyting::Diamond),
            Heyting::Diamond
        );
    }

    #[test]
    fn implies_delegates_to_heyting() {
        assert_eq!(
            OmegaLogic::implies(&Heyting::Coal, &Heyting::Diamond),
            Heyting::Diamond
        );
        assert_eq!(
            OmegaLogic::implies(&Heyting::Diamond, &Heyting::Bot),
            Heyting::Bot
        );
    }

    #[test]
    fn excluded_middle_fails_for_intermediate_values() {
        // In a Heyting algebra, a ∨ ¬a ≠ ⊤ for intermediate values
        // ¬a = a ⇒ ⊥
        let a = Heyting::Coal;
        let not_a = OmegaLogic::implies(&a, &OmegaLogic::falsity());
        let em = OmegaLogic::or(&a, &not_a);
        // Coal ∨ ¬Coal should NOT be Diamond (excluded middle fails)
        // This demonstrates the intuitionistic character
        assert_ne!(em, Heyting::Diamond);
    }
}
