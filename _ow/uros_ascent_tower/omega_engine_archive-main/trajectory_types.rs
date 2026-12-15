use crate::obstruction_engine::adapters::density_matrix::DensityMatrix;

pub struct EvaluationTrajectory {
    pub states: Vec<DensityMatrix>,
    pub collapse_threshold: f64,
}
