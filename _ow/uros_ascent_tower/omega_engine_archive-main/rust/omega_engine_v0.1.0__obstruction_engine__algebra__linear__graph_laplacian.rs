use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

pub fn graph_laplacian_dense(graph: &FinitePosetGraph) -> Vec<f64> {
    let n = graph.node_count();
    let mut lap = vec![0.0; n * n];

    for &(i, j) in graph.edges() {
        lap[i * n + i] += 1.0;
        lap[j * n + j] += 1.0;
        lap[i * n + j] -= 1.0;
        lap[j * n + i] -= 1.0;
    }

    lap
}
