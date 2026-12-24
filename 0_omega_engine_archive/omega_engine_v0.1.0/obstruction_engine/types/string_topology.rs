#[derive(Debug, Clone, PartialEq)]
pub struct Loop {
    points: Vec<Vec<f64>>,
}

impl Loop {
    pub fn points(&self) -> &[Vec<f64>] {
        &self.points
    }
}
