#[derive(Debug, Clone)]
pub struct CoreDiagnostics {
    pub reconstruction_error: f64,
    pub dual_stationary: bool,
    pub box_feasible: bool,
    pub kkt_like: bool,
    pub iterations_executed: usize,
    pub numerically_converged: bool,
}
