use super::finite_poset_graph::FinitePosetGraph;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TwoCell {
    pub boundary: Vec<(usize, i8)>, // (edge_index, orientation ±1)
}

#[derive(Debug, Clone)]
pub struct TwoCellComplex {
    pub graph: FinitePosetGraph,
    pub two_cells: Vec<TwoCell>,
}
