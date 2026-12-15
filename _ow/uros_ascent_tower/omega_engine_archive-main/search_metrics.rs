#[derive(Debug, Clone, Default)]
pub struct ObserverMetrics {
    pub local_delta: f64,
    pub boundary_delta: f64,
}

#[derive(Debug, Clone, Default)]
pub struct TargetedMetrics {
    pub iterations: usize,
    pub total_phi_drop: f64,
    pub focus_size: usize,
    pub graph_size: usize,
}
