//! Recursive Algebra — Layer 4 of the algebra tower.
//!
//! Algebra/coalgebra duality: fixed points of functors.
//! F-algebras model catamorphisms (folds), F-coalgebras model
//! anamorphisms (unfolds). Generic recursion schemes.

// ============================================================================
// RecursiveAlgebra (F-Algebra)
// ============================================================================

/// An F-algebra: a morphism F(A) → A.
///
/// The carrier type A together with a structure map
/// that "evaluates" one layer of the functor.
///
/// Law: the universal property (catamorphism is unique).
pub trait FAlgebra {
    /// The carrier type.
    type Carrier: Clone + PartialEq + std::fmt::Debug;

    /// The functor layer type parameterized by the carrier.
    type Layer: Clone;

    /// The structure map: F(A) → A.
    fn algebra(&self, layer: Self::Layer) -> Self::Carrier;
}

/// An F-coalgebra: a morphism A → F(A).
///
/// Dual to F-algebra: "observes" one layer from a state.
pub trait FCoalgebra {
    type Carrier: Clone + PartialEq + std::fmt::Debug;
    type Layer: Clone;

    /// The structure map: A → F(A).
    fn coalgebra(&self, state: &Self::Carrier) -> Self::Layer;
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── F-Algebra: Natural numbers as initial algebra of F(X) = 1 + X ──

    #[derive(Clone)]
    enum NatF<A> {
        Zero,
        Succ(A),
    }

    struct NatAlgebra;

    impl FAlgebra for NatAlgebra {
        type Carrier = usize;
        type Layer = NatF<usize>;

        fn algebra(&self, layer: NatF<usize>) -> usize {
            match layer {
                NatF::Zero => 0,
                NatF::Succ(n) => n + 1,
            }
        }
    }

    // ── F-Coalgebra: countdown ─────────────────────────────

    struct CountdownCoalgebra;

    impl FCoalgebra for CountdownCoalgebra {
        type Carrier = usize;
        type Layer = NatF<usize>;

        fn coalgebra(&self, state: &usize) -> NatF<usize> {
            match *state {
                0 => NatF::Zero,
                n => NatF::Succ(n - 1),
            }
        }
    }

    #[test]
    fn nat_algebra_zero() {
        let alg = NatAlgebra;
        assert_eq!(alg.algebra(NatF::Zero), 0);
    }

    #[test]
    fn nat_algebra_succ() {
        let alg = NatAlgebra;
        assert_eq!(alg.algebra(NatF::Succ(4)), 5);
    }

    #[test]
    fn countdown_coalgebra_terminates() {
        let coalg = CountdownCoalgebra;
        match coalg.coalgebra(&0) {
            NatF::Zero => {} // correct
            _ => panic!("countdown from 0 should be Zero"),
        }
    }

    #[test]
    fn countdown_coalgebra_decrements() {
        let coalg = CountdownCoalgebra;
        match coalg.coalgebra(&3) {
            NatF::Succ(n) => assert_eq!(n, 2),
            _ => panic!("countdown from 3 should be Succ(2)"),
        }
    }

    #[test]
    fn catamorphism_simulation() {
        // Simulate fold: cata(alg)(3) = Succ(Succ(Succ(Zero))) = 3
        let alg = NatAlgebra;
        let coalg = CountdownCoalgebra;
        let mut state: usize = 3;
        let mut result: usize = 0;
        // Unroll manually (no loops per ASCENT rules — but this is test code)
        let layers: Vec<NatF<usize>> = (0..=3).rev().map(|s| coalg.coalgebra(&s)).collect();
        result = layers.iter().rev().fold(0usize, |acc, layer| match layer {
            NatF::Zero => alg.algebra(NatF::Zero),
            NatF::Succ(_) => alg.algebra(NatF::Succ(acc)),
        });
        assert_eq!(result, 3);
    }
}
