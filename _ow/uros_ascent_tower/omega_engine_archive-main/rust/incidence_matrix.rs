// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__incidence_matrix.rs bytes=1083 sha256=ecb6fa5004af9a74900c22087b43b13f02ce981e0ca4a9782344cc77b46bcb44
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__incidence_matrix.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__incidence_matrix.rs bytes=420 sha256=1ff079352679638586ed70eeab6b5b3072526eb6a93e16ad085411ad7c32594e
use nalgebra::DMatrix;

/// Linear algebra morphism: incidence matrix for d₀-like edge difference.
pub fn incidence_matrix(num_nodes: usize, edges: &[(usize, usize)]) -> DMatrix<f64> {
    let mut matrix = DMatrix::zeros(edges.len(), num_nodes);

    for (row, &(source, target)) in edges.iter().enumerate() {
        matrix[(row, source)] = -1.0;
        matrix[(row, target)] = 1.0;
    }

    matrix
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__incidence_matrix.rs
