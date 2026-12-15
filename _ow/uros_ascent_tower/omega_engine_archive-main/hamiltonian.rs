use crate::obstruction_engine::types::sign_graph_types::HamiltonianDescriptor;

pub fn build_symmetric_adjacency_matrix(desc: &HamiltonianDescriptor) -> Vec<Vec<f64>> {
    let n = desc.n_sites;
    let mut adj_matrix = vec![vec![0.0f64; n]; n];

    if let Some(hopping) = &desc.hopping {
        assert_eq!(
            hopping.len(),
            desc.adjacency.len(),
            "hopping length mismatch"
        );
    }

    if let Some(edge_signs) = &desc.edge_signs {
        assert_eq!(
            edge_signs.len(),
            desc.adjacency.len(),
            "edge_signs length mismatch"
        );
    }

    for (i, &(u, v)) in desc.adjacency.iter().enumerate() {
        assert!(u < n && v < n, "adjacency index out of bounds");

        let t = desc
            .hopping
            .as_ref()
            .and_then(|h| h.get(i))
            .copied()
            .unwrap_or(1.0);
        assert!(t.is_finite(), "hopping amplitude must be finite");

        let sign = desc
            .edge_signs
            .as_ref()
            .and_then(|s| s.get(i))
            .map(|&s| match s {
                0 => 1.0,
                1 => -1.0,
                _ => panic!("invalid edge sign encoding"),
            })
            .unwrap_or(1.0);

        adj_matrix[u][v] += -t * sign;
        adj_matrix[v][u] += -t * sign;
    }

    adj_matrix
}
