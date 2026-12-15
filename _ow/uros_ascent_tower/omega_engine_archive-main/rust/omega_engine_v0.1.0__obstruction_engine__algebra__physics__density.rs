//! Density operator algebra
//! Algebraic density object interface only.

pub trait DensityOperator {
    fn dimension(&self) -> usize;
    fn trace_one(&self) -> bool;
    fn positive_semidefinite_witness(&self) -> bool;
}
