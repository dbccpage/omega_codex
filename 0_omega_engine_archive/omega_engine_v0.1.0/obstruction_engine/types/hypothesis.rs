#[derive(Debug, Clone)]
pub struct Observation {
    pub inputs: Vec<f64>,
    pub output: f64,
}

#[derive(Debug, Clone)]
pub struct Query {
    pub text: String,
}
