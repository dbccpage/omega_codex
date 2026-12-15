//! Physics observables are diagnostic/structural only.
//! They MUST NOT be used for candidate acceptance.
//! Descent uses only Φ₁ and Ξ.

pub trait PhysicsObservable {
    type State;
    type Value;

    fn measure_structural(&self, state: &Self::State) -> Self::Value;
}
