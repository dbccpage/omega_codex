use crate::obstruction_engine::types::Obstruction;

/// Diagnostic only.
/// MUST NOT be used for acceptance, ranking, rewards, or descent.
pub fn obstruction_support_observable(obstruction: &Obstruction, eps: f64) -> Vec<usize> {
    obstruction
        .delta()
        .iter()
        .enumerate()
        .filter(|(_, value)| value.abs() > eps)
        .map(|(index, _)| index)
        .collect()
}

/// Diagnostic only.
pub fn obstruction_support_size_observable(obstruction: &Obstruction, eps: f64) -> usize {
    obstruction_support_observable(obstruction, eps).len()
}
