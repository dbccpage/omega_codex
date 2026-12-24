use crate::obstruction_engine::types::PresheafSimplex;

pub fn boundary<F: Clone>(simplex: &PresheafSimplex<F>) -> Vec<PresheafSimplex<F>> {
    crate::obstruction_engine::algebra::homological::simplex_boundary::boundary(simplex)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedFace<F> {
    pub omitted_vertex: usize,
    pub sign: i8,
    pub vertices: Vec<F>,
}

pub fn signed_boundary<F: Clone>(vertices: &[F]) -> Vec<SignedFace<F>> {
    (0..vertices.len())
        .map(|omitted_vertex| SignedFace {
            omitted_vertex,
            sign: if omitted_vertex % 2 == 0 { 1 } else { -1 },
            vertices: vertices
                .iter()
                .enumerate()
                .filter_map(|(idx, vertex)| (idx != omitted_vertex).then(|| vertex.clone()))
                .collect(),
        })
        .collect()
}

pub fn boundary_cardinality(simplex_dimension: usize) -> usize {
    simplex_dimension + 1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_boundary_omits_each_vertex_with_alternating_sign() {
        let faces = signed_boundary(&["a", "b", "c"]);
        assert_eq!(faces.len(), 3);
        assert_eq!(faces[0].sign, 1);
        assert_eq!(faces[1].sign, -1);
        assert_eq!(faces[2].vertices, vec!["a", "b"]);
    }

    #[test]
    fn boundary_cardinality_matches_simplex_dimension() {
        assert_eq!(boundary_cardinality(0), 1);
        assert_eq!(boundary_cardinality(2), 3);
        assert_eq!(boundary_cardinality(3), 4);
    }
}
