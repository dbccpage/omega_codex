#[derive(Debug, Clone)]
pub enum SolverError {
    DimensionMismatch { expected: usize, got: usize },
    NonFiniteInput,
    NonConvergence { iterations: usize, residual: f64 },
    InvalidTopology,
    NumericalFailure(String),
}

impl std::fmt::Display for SolverError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self)
    }
}

impl std::error::Error for SolverError {}
