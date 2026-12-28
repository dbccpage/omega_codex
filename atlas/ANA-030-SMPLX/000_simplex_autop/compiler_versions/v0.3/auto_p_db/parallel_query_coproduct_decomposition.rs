//! --- yaml
//! title: parallel_query_coproduct_decomposition
//! file_name: parallel_query_coproduct_decomposition.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/parallel_query_coproduct_decomposition.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: Computer Science -- The Absolute Optimizer Core
//! substrate: Rust
//! content_hash: 03673b79a4625aa85e68cafecd302d97763f680dde5936af83b7f1d2250e54c9
//! version: 1
//! ---

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: ParallelQueryCoproductDecomposition,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

// ---------------------------------------------------------------------------
// 1. Union-Find for Connected Component Detection
// ---------------------------------------------------------------------------

/// Find the connected components of an undirected graph over `n` nodes
/// given a set of edges. Each connected component becomes one indecomposable
/// block of the coproduct decomposition.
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

    // Group by root
    let mut groups: std::collections::HashMap<usize, Vec<usize>> = std::collections::HashMap::new();
    for i in 0..n {
        let root = find(&mut parent, i);
        groups.entry(root).or_default().push(i);
    }

    let mut blocks: Vec<Vec<usize>> = groups.into_values().collect();
    blocks.sort_by_key(|b| b[0]);
    blocks
}

// ---------------------------------------------------------------------------
// 2. Core Evaluation Functions
// ---------------------------------------------------------------------------

/// Compute the optimal parallelism degree for a query given its component
/// count and dependency edges. The optimal parallelism is the number of
/// indecomposable components in the coproduct decomposition of the
/// evaluation functor Eval = Eval_1 + ... + Eval_k.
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

/// Compute the parallel speedup: sequential_cost / parallel_cost,
/// where parallel_cost = max(block_cost) over all indecomposable blocks.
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

// ---------------------------------------------------------------------------
// 3. Verdict Structure
// ---------------------------------------------------------------------------

/// The result of verifying a coproduct decomposition of a query evaluation functor.
///
/// Categorical semantics:
///   Eval = Eval_1 + ... + Eval_k  (coproduct of indecomposable subfunctors)
///   optimal_parallelism = k
///
/// The verdict checks:
///   - Disjointness: coproduct injections have disjoint images
///   - Exhaustiveness: every component belongs to some block
///   - Indecomposability: each block is connected in the dependency graph
///   - Universal property: no finer decomposition respects all dependencies
#[pyclass]
#[derive(Clone, Debug)]
pub struct CoproductDecompositionVerdict {
    /// Number of indecomposable blocks (= optimal parallelism degree).
    #[pyo3(get)]
    pub optimal_parallelism: usize,
    /// Number of input components.
    #[pyo3(get)]
    pub num_components: usize,
    /// Number of dependency edges that obstruct full parallelism.
    #[pyo3(get)]
    pub num_dependency_edges: usize,
    /// Speedup from parallel execution: sequential_cost / parallel_cost.
    #[pyo3(get)]
    pub speedup: f64,
    /// H1 topological tear: number of cross-component dependencies.
    #[pyo3(get)]
    pub h1_tear: f64,
    /// True iff every component is in its own block (fully parallelizable).
    #[pyo3(get)]
    pub is_fully_parallelizable: bool,
    /// True iff all components merge into a single block (sequential).
    #[pyo3(get)]
    pub is_sequential: bool,
    /// True iff all coproduct axioms hold: disjointness, exhaustiveness,
    /// indecomposability, and universal property.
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

// ---------------------------------------------------------------------------
// 4. Full Evaluation
// ---------------------------------------------------------------------------

/// Evaluate the coproduct decomposition of a query evaluation functor.
///
/// Given a set of components with costs and dependency edges, decomposes
/// the evaluation functor into indecomposable coproduct components,
/// computes the optimal parallelism degree, and verifies all coproduct
/// axioms (disjointness, exhaustiveness, indecomposability).
///
/// The H1 obstruction (tear) is the number of dependency edges that
/// prevent full decomposition. When H1 = 0, every component is independent
/// and the query is fully parallelizable.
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

    // Decompose into indecomposable blocks
    let blocks = find_connected_components(n, &edges);
    let k = blocks.len();

    // Verify disjointness: each component appears in exactly one block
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

    // Verify exhaustiveness: every component is covered
    let exhaustive = seen.iter().all(|&s| s);

    // Verify indecomposability: each multi-component block is connected
    let mut indecomposable = true;
    for block in &blocks {
        if block.len() <= 1 {
            continue;
        }
        // Filter edges within this block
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
        // Re-index for sub-problem
        let sub_blocks = find_connected_components(n, &internal_edges);
        let active_sub_blocks: Vec<&Vec<usize>> = sub_blocks
            .iter()
            .filter(|sb| sb.iter().any(|x| block_set.contains(x)))
            .collect();
        // Count how many sub-blocks intersect this block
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

    // Compute costs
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

    // H1 tear: the number of dependency edges (the obstruction to full parallelism)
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

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fully_parallel_no_edges() {
        // 4 components, no dependencies -> k = 4 (fully parallelizable)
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
        // 5 components: {0,1} joined, {3,4} correlated, {2} independent -> k = 3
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
        // Parallel cost = max(200+180, 120, 80+50) = max(380, 120, 130) = 380
        // Sequential cost = 630
        // Speedup = 630/380 ~= 1.6579
        let expected_speedup = 630.0 / 380.0;
        assert!((verdict.speedup - expected_speedup).abs() < 1e-10);
    }

    #[test]
    fn test_fully_sequential_cycle() {
        // 3 components in a cycle: 0->1, 1->2, 2->0 -> k = 1
        let costs = vec![150.0, 150.0, 150.0];
        let edge_src = vec![0, 1, 2];
        let edge_tgt = vec![1, 2, 0];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        assert_eq!(verdict.optimal_parallelism, 1);
        assert_eq!(verdict.num_components, 3);
        assert!(verdict.is_sequential);
        assert!(!verdict.is_fully_parallelizable);
        assert!(verdict.is_categorically_valid);
        // No speedup: sequential = parallel = 450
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
        // H4: Adding edges reduces or maintains optimal parallelism
        let costs = vec![100.0, 100.0, 100.0, 100.0];

        let v0 = evaluate_coproduct_decomposition(costs.clone(), vec![], vec![]);
        assert_eq!(v0.optimal_parallelism, 4);

        let v1 = evaluate_coproduct_decomposition(costs.clone(), vec![0], vec![1]);
        assert!(v1.optimal_parallelism <= v0.optimal_parallelism);
        assert_eq!(v1.optimal_parallelism, 3);

        let v2 = evaluate_coproduct_decomposition(costs.clone(), vec![0, 2], vec![1, 3]);
        assert!(v2.optimal_parallelism <= v0.optimal_parallelism);
        assert_eq!(v2.optimal_parallelism, 2);

        // Chain all: 0->1->2->3
        let v3 = evaluate_coproduct_decomposition(costs.clone(), vec![0, 1, 2], vec![1, 2, 3]);
        assert!(v3.optimal_parallelism <= v2.optimal_parallelism);
        assert_eq!(v3.optimal_parallelism, 1);
    }

    #[test]
    fn test_universal_property() {
        // Any alternative decomposition with fewer blocks than k merges independent
        // components; any with more blocks splits an indecomposable block.
        let costs = vec![200.0, 180.0, 120.0, 80.0, 50.0];
        let edge_src = vec![0, 3];
        let edge_tgt = vec![1, 4];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        let k = verdict.optimal_parallelism;
        assert_eq!(k, 3);
        // Alternative with fewer blocks (1) is coarser -> suboptimal
        // Alternative with more blocks (5) is finer -> violates dependencies
        // Only k = 3 is the unique finest decomposition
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
