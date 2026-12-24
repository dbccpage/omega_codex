#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegionGraph {
    region_dims: Vec<usize>,
    structure_maps: Vec<(usize, usize)>,
}

pub type FactorizationAlgebra = RegionGraph;
