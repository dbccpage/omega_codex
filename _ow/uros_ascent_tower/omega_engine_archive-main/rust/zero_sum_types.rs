#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PositiveRootIndex {
    pub i: usize,
    pub j: usize,
}

#[derive(Debug, Clone)]
pub struct ZeroSumCoordinateState21 {
    pub coordinates: [f64; 21],
}

impl ZeroSumCoordinateState21 {
    pub fn new() -> Self {
        Self {
            coordinates: [0.0; 21],
        }
    }
}

impl Default for ZeroSumCoordinateState21 {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone)]
pub struct A20PositiveRootIndexSet {
    pub roots: Vec<PositiveRootIndex>,
}
