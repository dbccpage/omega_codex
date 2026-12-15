use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::failure_operator::OperatorFailure;
use crate::obstruction_engine::analysis::{phi, support_size};
use crate::obstruction_engine::kernel::operator_trait::OperatorTrait;
use crate::obstruction_engine::types::Obstruction;
use crate::obstruction_engine::validation::topology::same_topology;

pub trait Reducer: OperatorTrait {}

/// Evaluates if the transformation strictly adheres to general topological reduction invariants:
/// 1. Topology must be rigidly preserved (no disconnected boundaries added/removed).
/// 2. Dimensionality remains exactly equivalent.
/// 3. Structural support size is monotonically non-increasing.
/// 4. Global defect energy (Phi) is monotonically non-increasing.
pub fn satisfies_reduction_limits(before: &Obstruction, after: &Obstruction) -> bool {
    same_topology(before, after)
        && after.dimension() == before.dimension()
        && support_size(after, 1e-12) <= support_size(before, 1e-12)
        && phi(after).unwrap_or(f64::INFINITY) <= phi(before).unwrap_or(f64::INFINITY) + 1e-8
}


