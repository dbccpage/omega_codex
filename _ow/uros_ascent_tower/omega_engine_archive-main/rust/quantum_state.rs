//! Quantum State Structure
//! Structural state only.

pub trait QuantumState {
    type Scalar;

    fn dimension(&self) -> usize;
    fn amplitudes(&self) -> &[Self::Scalar];
}
