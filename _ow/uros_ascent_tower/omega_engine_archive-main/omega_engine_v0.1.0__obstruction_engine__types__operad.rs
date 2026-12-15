use std::collections::BTreeSet;

pub type Region = BTreeSet<usize>;

#[derive(Debug, Clone, PartialEq)]
pub struct LocalObs {
    pub region: Region,
    pub value: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Composition {
    pub outer: Region,
    pub inners: Vec<LocalObs>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct OperadMetrics {
    pub success_rate: f64,
    pub mean_phi_delta: f64,
    pub rejection_rate: f64,
}
