//! Algebra: F-Algebra and Fixed Point Structures — dsl/f_algebra.rs
//!
//! Provides the pure structural interfaces for folding (evaluating algebraic structures)
//! and projecting out of recursive fixed points.

/// A pure F-Algebra contract defining a structure-preserving map from `F<A>` to `A`.
pub trait FAlgebra<F, A> {
    fn evaluate(&self, functor: F) -> A;
}

/// A projection trait for unwrapping one layer of a recursive or fixed-point structure.
pub trait FixedPointProjector {
    type Layer;

    fn unfix(self) -> Self::Layer;
}
