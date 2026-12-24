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
