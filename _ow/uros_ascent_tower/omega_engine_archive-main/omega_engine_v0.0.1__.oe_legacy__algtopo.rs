
pub use crate::ascent::theory::ontology::simplicial_complex_types::SimplicialComplex;

pub fn h1_rank(complex: &SimplicialComplex) -> i64 {
    complex.beta1_estimate().max(0)
}

pub fn boundary_edge(edge: (usize, usize)) -> (usize, usize, i32, i32) {
    (edge.1, edge.0, 1, -1) // (+1)·v + (-1)·u
}

pub fn has_h1_obstruction(complex: &SimplicialComplex) -> bool {
    h1_rank(complex) > 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_triangle_euler() {
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![(0, 1, 2)],
        };
        assert_eq!(c.euler_char(), 1);
    }

    #[test]
    fn test_cycle_has_h1() {
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![],
        };
        assert!(has_h1_obstruction(&c));
    }

    #[test]
    fn test_tree_no_h1() {
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2, 3],
            edges: vec![(0, 1), (1, 2), (1, 3)],
            faces: vec![],
        };
        assert!(!has_h1_obstruction(&c));
    }
}
