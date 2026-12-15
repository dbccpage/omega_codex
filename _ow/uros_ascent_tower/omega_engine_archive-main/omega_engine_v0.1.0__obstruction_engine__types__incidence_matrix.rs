use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use nalgebra::DMatrix;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum IncidenceMatrixError {
    #[error("edge endpoint {0} is out of range for {1} vertices")]
    IndexOutOfRange(usize, usize),
}

pub fn incidence_matrix(
    n_vertices: usize,
    edges: &[(usize, usize)],
) -> Result<DMatrix<f64>, IncidenceMatrixError> {
    let n_edges = edges.len();
    let mut b = DMatrix::zeros(n_edges, n_vertices);
    for (e, &(src, dst)) in edges.iter().enumerate() {
        if src >= n_vertices {
            return Err(IncidenceMatrixError::IndexOutOfRange(src, n_vertices));
        }
        if dst >= n_vertices {
            return Err(IncidenceMatrixError::IndexOutOfRange(dst, n_vertices));
        }
        b[(e, src)] = -1.0;
        b[(e, dst)] = 1.0;
    }
    Ok(b)
}

pub fn incidence_matrix_from_graph(
    graph: &FinitePosetGraph,
) -> Result<DMatrix<f64>, IncidenceMatrixError> {
    incidence_matrix(graph.num_nodes(), graph.edges())
}
