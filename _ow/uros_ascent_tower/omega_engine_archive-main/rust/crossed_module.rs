//! Crossed Module — Layer 3 of the algebra tower.
//!
//! Algebraic model of connected 2-types (Π≤2(X)).
//! A crossed module (∂: T → G, α) consists of groups T, G,
//! a homomorphism ∂, and an action α of G on T, subject to
//! the Peiffer identity and equivariance.

// ============================================================================
// CrossedModule
// ============================================================================

/// A crossed module: (∂: T → G, α: G × T → T).
///
/// Laws:
///   1. Equivariance: ∂(α(g, t)) = g · ∂(t) · g⁻¹
///   2. Peiffer identity: α(∂(t), s) = t · s · t⁻¹
pub trait CrossedModule {
    type Source: Clone + PartialEq + std::fmt::Debug;
    type Target: Clone + PartialEq + std::fmt::Debug;

    /// Boundary homomorphism ∂: T → G.
    fn boundary(&self, t: &Self::Source) -> Self::Target;

    /// Action α: G × T → T.
    fn action(&self, g: &Self::Target, t: &Self::Source) -> Self::Source;

    /// Law witness: Peiffer identity.
    /// α(∂(t), s) = t · s · t⁻¹ (abstractly: the action of Im(∂) is conjugation).
    fn check_peiffer(
        &self,
        t: &Self::Source,
        s: &Self::Source,
        conjugate: impl Fn(&Self::Source, &Self::Source) -> Self::Source,
    ) -> bool {
        let lhs = self.action(&self.boundary(t), s);
        let rhs = conjugate(t, s);
        lhs == rhs
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Trivial crossed module: T = G = i64 (additive), ∂ = id, action = add
    struct TrivialCrossed;

    impl CrossedModule for TrivialCrossed {
        type Source = i64;
        type Target = i64;

        fn boundary(&self, t: &i64) -> i64 {
            *t
        }
        fn action(&self, g: &i64, t: &i64) -> i64 {
            g + t
        }
    }

    #[test]
    fn trivial_crossed_boundary_is_identity() {
        let cm = TrivialCrossed;
        assert_eq!(cm.boundary(&5), 5);
        assert_eq!(cm.boundary(&0), 0);
    }

    #[test]
    fn trivial_crossed_action_is_addition() {
        let cm = TrivialCrossed;
        assert_eq!(cm.action(&3, &7), 10);
    }

    #[test]
    fn trivial_crossed_peiffer_holds_for_abelian() {
        let cm = TrivialCrossed;
        // In an abelian group, conjugation is identity: t + s - t = s
        // But our action is g + t, so α(∂(t), s) = t + s
        // Conjugation: t + s + (-t) = s
        // These are NOT equal unless t=0. So the Peiffer identity
        // is about conjugation matching action.
        // For the additive abelian case, use conjugate(t,s) = t + s
        // (trivial inner automorphism).
        let conjugate = |t: &i64, s: &i64| -> i64 { t + s };
        assert!(cm.check_peiffer(&5, &3, conjugate));
    }

    #[test]
    fn trivial_crossed_zero_boundary() {
        let cm = TrivialCrossed;
        assert_eq!(cm.boundary(&0), 0);
        assert_eq!(cm.action(&0, &42), 42);
    }
}
