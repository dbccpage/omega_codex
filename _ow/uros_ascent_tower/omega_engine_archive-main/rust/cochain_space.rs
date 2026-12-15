use crate::obstruction_engine::types::gf2::CochainVector;
use crate::obstruction_engine::types::{FinitePosetGraph, Obstruction};

pub fn dim_c1(obstruction: &Obstruction) -> usize {
    obstruction.dimension()
}

pub fn dim_c0(graph: &FinitePosetGraph) -> usize {
    graph.num_nodes()
}

pub fn dim_c1_graph(graph: &FinitePosetGraph) -> usize {
    graph.num_edges()
}

pub fn same_c1_dimension(left: &Obstruction, right: &Obstruction) -> bool {
    left.dimension() == right.dimension()
}

pub fn cochain_space_dim(num_edges: usize) -> usize {
    num_edges
}

pub fn cochain_basis(num_edges: usize) -> Vec<CochainVector> {
    (0..num_edges)
        .map(|edge| CochainVector::new(vec![edge], num_edges))
        .collect()
}

pub fn cochain_space_cardinality(num_edges: usize) -> Option<usize> {
    1usize.checked_shl(num_edges as u32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cochain_basis_has_one_generator_per_edge() {
        let basis = cochain_basis(3);
        assert_eq!(basis.len(), 3);
        assert_eq!(basis[0].support.cols, vec![0]);
        assert_eq!(basis[2].support.cols, vec![2]);
    }

    #[test]
    fn cochain_space_cardinality_is_power_of_two() {
        assert_eq!(cochain_space_cardinality(0), Some(1));
        assert_eq!(cochain_space_cardinality(3), Some(8));
    }
}
