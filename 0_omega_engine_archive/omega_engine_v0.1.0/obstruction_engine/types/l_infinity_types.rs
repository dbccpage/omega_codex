#[derive(Debug, Clone)]
pub struct GradedElement {
    pub id: String,
    pub degree: i32,
    pub coefficients: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct HigherHomotopyCell {
    pub arity: usize,
    pub inputs: Vec<String>,
    pub bridging_coefficients: Vec<f64>,
    pub correction_degree: i32,
    pub residual_after: f64,
}
