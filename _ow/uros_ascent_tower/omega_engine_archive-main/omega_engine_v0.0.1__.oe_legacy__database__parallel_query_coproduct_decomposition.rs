
use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: ParallelQueryCoproductDecomposition,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

fn find_connected_components(n: usize, edges: &[(usize, usize)]) -> Vec<Vec<usize>> {
    let mut parent: Vec<usize> = (0..n).collect();
    let mut rank: Vec<usize> = vec![0; n];

    fn find(parent: &mut [usize], x: usize) -> usize {
        let mut x = x;
        while parent[x] != x {
            parent[x] = parent[parent[x]]; // path compression
            x = parent[x];
        }
        x
    }

    fn union(parent: &mut [usize], rank: &mut [usize], a: usize, b: usize) {
        let mut ra = find(parent, a);
        let mut rb = find(parent, b);
        if ra == rb {
            return;
        }
        if rank[ra] < rank[rb] {
            std::mem::swap(&mut ra, &mut rb);
        }
        parent[rb] = ra;
        if rank[ra] == rank[rb] {
            rank[ra] += 1;
        }
    }

    for &(src, tgt) in edges {
        union(&mut parent, &mut rank, src, tgt);
    }

    let mut groups: std::collections::HashMap<usize, Vec<usize>> = std::collections::HashMap::new();
    for i in 0..n {
        let root = find(&mut parent, i);
        groups.entry(root).or_default().push(i);
    }

    let mut blocks: Vec<Vec<usize>> = groups.into_values().collect();
    blocks.sort_by_key(|b| b[0]);
    blocks
}

#[pyfunction]
pub fn compute_optimal_parallelism(
    num_components: usize,
    edge_sources: Vec<usize>,
    edge_targets: Vec<usize>,
) -> usize {
    assert_eq!(
        edge_sources.len(),
        edge_targets.len(),
        "Edge source and target arrays must have equal length"
    );
    let edges: Vec<(usize, usize)> = edge_sources.into_iter().zip(edge_targets).collect();
    let blocks = find_connected_components(num_components, &edges);
    blocks.len()
}

#[pyfunction]
pub fn compute_parallel_speedup(
    component_costs: Vec<f64>,
    edge_sources: Vec<usize>,
    edge_targets: Vec<usize>,
) -> f64 {
    assert_eq!(
        edge_sources.len(),
        edge_targets.len(),
        "Edge source and target arrays must have equal length"
    );
    let n = component_costs.len();
    let edges: Vec<(usize, usize)> = edge_sources.into_iter().zip(edge_targets).collect();
    let blocks = find_connected_components(n, &edges);

    let sequential_cost: f64 = component_costs.iter().sum();
    let parallel_cost: f64 = blocks
        .iter()
        .map(|block| block.iter().map(|&i| component_costs[i]).sum::<f64>())
        .fold(0.0_f64, f64::max);

    if parallel_cost > 0.0 {
        sequential_cost / parallel_cost
    } else {
        1.0
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct CoproductDecompositionVerdict {
    #[pyo3(get)]
    pub optimal_parallelism: usize,
    #[pyo3(get)]
    pub num_components: usize,
    #[pyo3(get)]
    pub num_dependency_edges: usize,
    #[pyo3(get)]
    pub speedup: f64,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub is_fully_parallelizable: bool,
    #[pyo3(get)]
    pub is_sequential: bool,
    #[pyo3(get)]
    pub is_categorically_valid: bool,
}

#[pymethods]
impl CoproductDecompositionVerdict {
    #[new]
    fn new(
        optimal_parallelism: usize,
        num_components: usize,
        num_dependency_edges: usize,
        speedup: f64,
        h1_tear: f64,
        is_fully_parallelizable: bool,
        is_sequential: bool,
        is_categorically_valid: bool,
    ) -> Self {
        CoproductDecompositionVerdict {
            optimal_parallelism,
            num_components,
            num_dependency_edges,
            speedup,
            h1_tear,
            is_fully_parallelizable,
            is_sequential,
            is_categorically_valid,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "CoproductDecompositionVerdict(k={}, n={}, edges={}, speedup={:.2}, valid={})",
            self.optimal_parallelism,
            self.num_components,
            self.num_dependency_edges,
            self.speedup,
            self.is_categorically_valid,
        )
    }
}

#[pyfunction]
pub fn evaluate_coproduct_decomposition(
    component_costs: Vec<f64>,
    edge_sources: Vec<usize>,
    edge_targets: Vec<usize>,
) -> CoproductDecompositionVerdict {
    assert_eq!(
        edge_sources.len(),
        edge_targets.len(),
        "Edge source and target arrays must have equal length"
    );
    let n = component_costs.len();
    assert!(n > 0, "Must have at least one component");

    let edges: Vec<(usize, usize)> = edge_sources
        .iter()
        .copied()
        .zip(edge_targets.iter().copied())
        .collect();

    let blocks = find_connected_components(n, &edges);
    let k = blocks.len();

    let mut seen = vec![false; n];
    let mut disjoint = true;
    for block in &blocks {
        for &cid in block {
            if seen[cid] {
                disjoint = false;
            }
            seen[cid] = true;
        }
    }

    let exhaustive = seen.iter().all(|&s| s);

    let mut indecomposable = true;
    for block in &blocks {
        if block.len() <= 1 {
            continue;
        }
        let block_set: std::collections::HashSet<usize> = block.iter().copied().collect();
        let internal_edges: Vec<(usize, usize)> = edges
            .iter()
            .filter(|(s, t)| block_set.contains(s) && block_set.contains(t))
            .copied()
            .collect();
        if internal_edges.is_empty() {
            indecomposable = false;
            continue;
        }
        let sub_blocks = find_connected_components(n, &internal_edges);
        let active_sub_blocks: Vec<&Vec<usize>> = sub_blocks
            .iter()
            .filter(|sb| sb.iter().any(|x| block_set.contains(x)))
            .collect();
        let intersecting: Vec<Vec<usize>> = active_sub_blocks
            .iter()
            .map(|sb| {
                sb.iter()
                    .filter(|x| block_set.contains(x))
                    .copied()
                    .collect::<Vec<_>>()
            })
            .filter(|v: &Vec<usize>| !v.is_empty())
            .collect();
        if intersecting.len() > 1 {
            indecomposable = false;
        }
    }

    let is_valid = disjoint && exhaustive && indecomposable;

    let sequential_cost: f64 = component_costs.iter().sum();
    let parallel_cost: f64 = blocks
        .iter()
        .map(|block| block.iter().map(|&i| component_costs[i]).sum::<f64>())
        .fold(0.0_f64, f64::max);
    let speedup = if parallel_cost > 0.0 {
        sequential_cost / parallel_cost
    } else {
        1.0
    };

    let h1_tear = edges.len() as f64;

    let is_fully_parallelizable = k == n;
    let is_sequential = k == 1 && n > 1;

    CoproductDecompositionVerdict {
        optimal_parallelism: k,
        num_components: n,
        num_dependency_edges: edges.len(),
        speedup,
        h1_tear,
        is_fully_parallelizable,
        is_sequential,
        is_categorically_valid: is_valid,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fully_parallel_no_edges() {
        let costs = vec![100.0, 100.0, 100.0, 100.0];
        let verdict = evaluate_coproduct_decomposition(costs, vec![], vec![]);

        assert_eq!(verdict.optimal_parallelism, 4);
        assert_eq!(verdict.num_components, 4);
        assert_eq!(verdict.num_dependency_edges, 0);
        assert!((verdict.speedup - 4.0).abs() < 1e-12);
        assert!(verdict.is_fully_parallelizable);
        assert!(!verdict.is_sequential);
        assert!(verdict.is_categorically_valid);
        assert!((verdict.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_partially_parallel_with_join() {
        let costs = vec![200.0, 180.0, 120.0, 80.0, 50.0];
        let edge_src = vec![0, 3];
        let edge_tgt = vec![1, 4];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        assert_eq!(verdict.optimal_parallelism, 3);
        assert_eq!(verdict.num_components, 5);
        assert_eq!(verdict.num_dependency_edges, 2);
        assert!(!verdict.is_fully_parallelizable);
        assert!(!verdict.is_sequential);
        assert!(verdict.is_categorically_valid);
        let expected_speedup = 630.0 / 380.0;
        assert!((verdict.speedup - expected_speedup).abs() < 1e-10);
    }

    #[test]
    fn test_fully_sequential_cycle() {
        let costs = vec![150.0, 150.0, 150.0];
        let edge_src = vec![0, 1, 2];
        let edge_tgt = vec![1, 2, 0];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        assert_eq!(verdict.optimal_parallelism, 1);
        assert_eq!(verdict.num_components, 3);
        assert!(verdict.is_sequential);
        assert!(!verdict.is_fully_parallelizable);
        assert!(verdict.is_categorically_valid);
        assert!((verdict.speedup - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_single_component() {
        let costs = vec![42.0];
        let verdict = evaluate_coproduct_decomposition(costs, vec![], vec![]);

        assert_eq!(verdict.optimal_parallelism, 1);
        assert_eq!(verdict.num_components, 1);
        assert!(!verdict.is_sequential); // single component is not "sequential" (needs n > 1)
        assert!(verdict.is_fully_parallelizable); // k == n == 1
        assert!(verdict.is_categorically_valid);
    }

    #[test]
    fn test_dependency_monotonicity() {
        let costs = vec![100.0, 100.0, 100.0, 100.0];

        let v0 = evaluate_coproduct_decomposition(costs.clone(), vec![], vec![]);
        assert_eq!(v0.optimal_parallelism, 4);

        let v1 = evaluate_coproduct_decomposition(costs.clone(), vec![0], vec![1]);
        assert!(v1.optimal_parallelism <= v0.optimal_parallelism);
        assert_eq!(v1.optimal_parallelism, 3);

        let v2 = evaluate_coproduct_decomposition(costs.clone(), vec![0, 2], vec![1, 3]);
        assert!(v2.optimal_parallelism <= v0.optimal_parallelism);
        assert_eq!(v2.optimal_parallelism, 2);

        let v3 = evaluate_coproduct_decomposition(costs.clone(), vec![0, 1, 2], vec![1, 2, 3]);
        assert!(v3.optimal_parallelism <= v2.optimal_parallelism);
        assert_eq!(v3.optimal_parallelism, 1);
    }

    #[test]
    fn test_universal_property() {
        let costs = vec![200.0, 180.0, 120.0, 80.0, 50.0];
        let edge_src = vec![0, 3];
        let edge_tgt = vec![1, 4];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        let k = verdict.optimal_parallelism;
        assert_eq!(k, 3);
    }

    #[test]
    fn test_compute_optimal_parallelism_helper() {
        let k = compute_optimal_parallelism(4, vec![0, 2], vec![1, 3]);
        assert_eq!(k, 2);
    }

    #[test]
    fn test_compute_parallel_speedup_helper() {
        let speedup = compute_parallel_speedup(vec![100.0, 100.0, 100.0, 100.0], vec![], vec![]);
        assert!((speedup - 4.0).abs() < 1e-12);
    }

    #[test]
    #[should_panic(expected = "Edge source and target arrays must have equal length")]
    fn test_mismatched_edge_arrays() {
        evaluate_coproduct_decomposition(vec![1.0, 2.0], vec![0], vec![]);
    }

    #[test]
    #[should_panic(expected = "Must have at least one component")]
    fn test_empty_components() {
        evaluate_coproduct_decomposition(vec![], vec![], vec![]);
    }
}
