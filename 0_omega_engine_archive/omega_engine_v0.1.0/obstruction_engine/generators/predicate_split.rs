use super::expr::Expr;
use crate::obstruction_engine::policies::hypothesis::Observation;

#[derive(Debug, Clone)]
pub struct PartitionCandidate {
    pub expr: Expr,
    pub true_is_right: bool,
}

pub fn select_observations(data: &[Observation], indices: &[usize]) -> Vec<Observation> {
    indices.iter().map(|&idx| data[idx].clone()).collect()
}
