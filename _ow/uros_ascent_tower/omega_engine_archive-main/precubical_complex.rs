use crate::obstruction_engine::types::precubical_cell::PrecubicalCell;

/// A container representing a precubical complex up to 3 dimensions.
#[derive(Debug, Clone)]
pub struct PrecubicalComplex {
    /// All cells organized by dimension.
    pub cells: Vec<Vec<PrecubicalCell>>,
}
