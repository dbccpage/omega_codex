/// Homological morphism d₀: C⁰ → C¹.
pub fn coboundary_0(edges: &[(usize, usize)], section: &[f64], num_nodes: usize) -> Vec<f64> {
    assert_eq!(section.len(), num_nodes);

    edges
        .iter()
        .map(|&(source, target)| section[target] - section[source])
        .collect()
}
