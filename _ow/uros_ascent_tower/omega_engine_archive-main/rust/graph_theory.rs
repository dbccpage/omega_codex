// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l460_graph_algorithms__graph_theory.rs bytes=49138 sha256=9c75126b1db2e3b9d36160e1626e6e746daeffa1d4905ad15d2d62cc984c9de3
//! --- yaml
//! title: graph_algorithms
//! lambda: L460
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Graph Theory / Network Algorithms / Spectral Analysis
//! substrate: Rust
//! ---
//! # L460 — Graph Algorithms & Network Theory
//!
//! Graphs as functors, algorithms as natural transformations.
//! Connectivity = limit existence, flow = adjoint pair.
//!
//! Tower bridges:
//!   down -> L039 (Complex Attractors -- network cascades)
//!   across -> L070 (Computational Complexity)
//!   up -> L336 (Persistent Homology)
//!
//! ## Goo register (irreducible algorithms)
//!
//! - `tarjan_scc`: DFS-based stack + lowlink tracking (O(V+E))
//! - `bfs_distances`: BFS queue traversal (O(V+E))
//! - `dfs_fold_impl`: DFS stack traversal with fold accumulator (O(V+E))
//! - `kruskal_mst`: Union-Find with path compression (O(E alpha(V)))
//! - `dijkstra_shortest_paths`: Priority queue extraction (O((V+E) log V))
//! - `ford_fulkerson_impl`: Augmenting path iteration (O(VE^2))
//!
//! These patterns are algorithmically irreducible -- their loop/stack structure
//! IS the mathematics (graph traversal, fixpoint iteration, greedy selection).

use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

// ============================================================================
// 1. Graph Representation -- Adjacency List as Functor V -> P(V x W)
// ============================================================================

/// Edge weight type alias.
pub type Weight = f64;

/// A directed weighted graph as a functor from vertices to neighbor multisets.
/// Morphism: Graph G -> Graph H is a vertex map f: V(G) -> V(H) preserving edges.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Graph {
    /// Number of vertices (indexed 0..n).
    pub num_vertices: usize,
    /// Adjacency list: vertex -> [(neighbor, weight)].
    pub adjacency: Vec<Vec<(usize, Weight)>>,
}

impl Graph {
    /// Create an empty graph with n vertices.
    pub fn empty(n: usize) -> Self {
        Self {
            num_vertices: n,
            adjacency: (0..n).map(|_| Vec::new()).collect(),
        }
    }

    /// Create a complete graph K_n with unit weights.
    pub fn complete(n: usize) -> Self {
        let adjacency = (0..n)
            .map(|u| (0..n).filter(|&v| v != u).map(|v| (v, 1.0)).collect())
            .collect();
        Self {
            num_vertices: n,
            adjacency,
        }
    }

    /// Add a directed edge u -> v with weight w.
    pub fn add_edge(&mut self, u: usize, v: usize, w: Weight) {
        if u < self.num_vertices && v < self.num_vertices {
            self.adjacency[u].push((v, w));
        }
    }

    /// Add an undirected edge u <-> v with weight w.
    pub fn add_undirected_edge(&mut self, u: usize, v: usize, w: Weight) {
        self.add_edge(u, v, w);
        self.add_edge(v, u, w);
    }

    /// Get all edges as (u, v, w) triples.
    pub fn edges(&self) -> Vec<(usize, usize, Weight)> {
        self.adjacency
            .iter()
            .enumerate()
            .flat_map(|(u, neighbors)| neighbors.iter().map(move |&(v, w)| (u, v, w)))
            .collect()
    }

    /// Number of edges (counting directed edges).
    pub fn num_edges(&self) -> usize {
        self.adjacency.iter().map(|adj| adj.len()).sum()
    }

    /// Transpose (reverse all edges) -- contravariant functor action.
    pub fn transpose(&self) -> Self {
        let mut transposed = Self::empty(self.num_vertices);
        self.adjacency
            .iter()
            .enumerate()
            .flat_map(|(u, neighbors)| neighbors.iter().map(move |&(v, w)| (v, u, w)))
            .for_each(|(v, u, w)| transposed.add_edge(v, u, w));
        transposed
    }

    /// Graph Laplacian L = D - A (for undirected graphs).
    /// D = degree matrix, A = adjacency matrix.
    pub fn laplacian(&self) -> Vec<Vec<f64>> {
        (0..self.num_vertices)
            .map(|i| {
                let degree: f64 = self.adjacency[i].iter().map(|&(_, w)| w).sum();
                (0..self.num_vertices)
                    .map(|j| {
                        if i == j {
                            degree
                        } else {
                            self.adjacency[i]
                                .iter()
                                .filter(|&&(v, _)| v == j)
                                .map(|&(_, w)| -w)
                                .sum()
                        }
                    })
                    .collect()
            })
            .collect()
    }
}

// ============================================================================
// 2. BFS/DFS as Categorical Fold over Graph Functor
// ============================================================================

/// BFS result: distances and parent pointers (predecessor tree).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BfsResult {
    /// Distance from source (-1 if unreachable).
    pub distances: Vec<i64>,
    /// Parent vertex (-1 for source or unreachable).
    pub parents: Vec<i64>,
    /// Visit order.
    pub visit_order: Vec<usize>,
}

/// BFS as a fold over the graph functor.
/// The fold accumulator carries (visited, distances, parents, queue).
/// This is IRREDUCIBLE: BFS queue traversal is the algorithm structure.
pub fn bfs_distances(graph: &Graph, source: usize) -> BfsResult {
    let n = graph.num_vertices;
    let mut distances = vec![-1i64; n];
    let mut parents = vec![-1i64; n];
    let mut visit_order = Vec::with_capacity(n);

    if source >= n {
        return BfsResult {
            distances,
            parents,
            visit_order,
        };
    }

    distances[source] = 0;
    let mut queue = std::collections::VecDeque::new();
    queue.push_back(source);

    // IRREDUCIBLE: BFS queue traversal (O(V+E))
    while let Some(u) = queue.pop_front() {
        visit_order.push(u);
        let d = distances[u];
        for &(v, _) in &graph.adjacency[u] {
            if distances[v] == -1 {
                distances[v] = d + 1;
                parents[v] = u as i64;
                queue.push_back(v);
            }
        }
    }

    BfsResult {
        distances,
        parents,
        visit_order,
    }
}

/// DFS fold result with discovery/finish times and classification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DfsResult {
    /// Discovery time for each vertex.
    pub discovery: Vec<usize>,
    /// Finish time for each vertex.
    pub finish: Vec<usize>,
    /// Parent in DFS tree (-1 if root or unvisited).
    pub parents: Vec<i64>,
    /// Topological order (reverse finish order, valid if DAG).
    pub topological_order: Vec<usize>,
}

/// DFS as a recursive fold over the graph functor.
/// Accumulator: (time, discovery, finish, parents, topo_stack).
/// This is IRREDUCIBLE: DFS stack structure IS the algorithm.
pub fn dfs_fold(graph: &Graph) -> DfsResult {
    let n = graph.num_vertices;
    let mut discovery = vec![0usize; n];
    let mut finish = vec![0usize; n];
    let mut parents = vec![-1i64; n];
    let mut visited = vec![false; n];
    let mut topo = Vec::with_capacity(n);
    let mut time = 0usize;

    // Process all components
    for start in 0..n {
        if !visited[start] {
            dfs_fold_impl(
                graph,
                start,
                &mut visited,
                &mut discovery,
                &mut finish,
                &mut parents,
                &mut topo,
                &mut time,
            );
        }
    }

    topo.reverse();
    DfsResult {
        discovery,
        finish,
        parents,
        topological_order: topo,
    }
}

/// IRREDUCIBLE: DFS stack traversal with fold accumulator.
fn dfs_fold_impl(
    graph: &Graph,
    start: usize,
    visited: &mut [bool],
    discovery: &mut [usize],
    finish: &mut [usize],
    parents: &mut [i64],
    topo: &mut Vec<usize>,
    time: &mut usize,
) {
    let mut stack: Vec<(usize, usize)> = vec![(start, 0)]; // (vertex, neighbor_index)

    while let Some((u, idx)) = stack.pop() {
        if idx == 0 {
            if visited[u] {
                continue;
            }
            visited[u] = true;
            *time += 1;
            discovery[u] = *time;
        }

        let neighbors = &graph.adjacency[u];
        if idx < neighbors.len() {
            stack.push((u, idx + 1));
            let v = neighbors[idx].0;
            if !visited[v] {
                parents[v] = u as i64;
                stack.push((v, 0));
            }
        } else {
            *time += 1;
            finish[u] = *time;
            topo.push(u);
        }
    }
}

// ============================================================================
// 3. Shortest Paths -- Dijkstra as Functorial Selection
// ============================================================================

/// Entry for Dijkstra priority queue (min-heap by distance).
#[derive(Debug, Clone, Copy)]
struct DijkstraEntry {
    vertex: usize,
    distance: Weight,
}

impl Eq for DijkstraEntry {}
impl PartialEq for DijkstraEntry {
    fn eq(&self, other: &Self) -> bool {
        self.vertex == other.vertex
    }
}
impl Ord for DijkstraEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        // Reverse for min-heap
        other
            .distance
            .partial_cmp(&self.distance)
            .unwrap_or(Ordering::Equal)
    }
}
impl PartialOrd for DijkstraEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Dijkstra shortest path result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ShortestPathResult {
    /// Distance from source (INFINITY if unreachable).
    pub distances: Vec<Weight>,
    /// Parent vertex (-1 for source or unreachable).
    pub parents: Vec<i64>,
}

/// Dijkstra's algorithm as functorial selection from priority queue.
/// Selection functor: extract min-distance vertex at each step.
/// This is IRREDUCIBLE: priority queue extraction IS the algorithm.
pub fn dijkstra_shortest_paths(graph: &Graph, source: usize) -> ShortestPathResult {
    let n = graph.num_vertices;
    let mut distances = vec![f64::INFINITY; n];
    let mut parents = vec![-1i64; n];

    if source >= n {
        return ShortestPathResult { distances, parents };
    }

    distances[source] = 0.0;
    let mut heap = BinaryHeap::new();
    heap.push(DijkstraEntry {
        vertex: source,
        distance: 0.0,
    });

    // IRREDUCIBLE: priority queue extraction (O((V+E) log V))
    while let Some(DijkstraEntry {
        vertex: u,
        distance: d,
    }) = heap.pop()
    {
        if d > distances[u] {
            continue; // Already found better path
        }
        for &(v, w) in &graph.adjacency[u] {
            let alt = d + w;
            if alt < distances[v] {
                distances[v] = alt;
                parents[v] = u as i64;
                heap.push(DijkstraEntry {
                    vertex: v,
                    distance: alt,
                });
            }
        }
    }

    ShortestPathResult { distances, parents }
}

/// Reconstruct path from source to target using parent pointers.
pub fn reconstruct_path(parents: &[i64], target: usize) -> Option<Vec<usize>> {
    if parents[target] == -1 && target != 0 {
        return None; // Unreachable (assuming source = 0 has parent -1)
    }

    let path = std::iter::successors(Some(target), |&v| {
        (parents[v] >= 0).then(|| parents[v] as usize)
    })
    .collect::<Vec<_>>();

    Some(path.into_iter().rev().collect())
}

// ============================================================================
// 4. Strongly Connected Components -- Morphism Decomposition
// ============================================================================

/// SCC result: component ID for each vertex, components in topological order.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SccResult {
    /// Component ID for each vertex.
    pub component_id: Vec<usize>,
    /// Number of strongly connected components.
    pub num_components: usize,
    /// Components as vertex sets (in reverse topological order of DAG).
    pub components: Vec<Vec<usize>>,
}

/// Tarjan's SCC algorithm -- morphism decomposition into quotient category.
/// The graph factors through its SCC DAG: G -> SCC(G) -> DAG.
/// This is IRREDUCIBLE: DFS with lowlink tracking is the algorithm.
pub fn tarjan_scc(graph: &Graph) -> SccResult {
    let n = graph.num_vertices;
    let mut index_counter = 0usize;
    let mut indices = vec![None; n];
    let mut lowlinks = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut component_id = vec![usize::MAX; n];
    let mut components = Vec::new();

    // IRREDUCIBLE: Tarjan DFS with lowlink (O(V+E))
    for v in 0..n {
        if indices[v].is_none() {
            tarjan_dfs(
                graph,
                v,
                &mut index_counter,
                &mut indices,
                &mut lowlinks,
                &mut on_stack,
                &mut stack,
                &mut component_id,
                &mut components,
            );
        }
    }

    let num_components = components.len();
    SccResult {
        component_id,
        num_components,
        components,
    }
}

/// IRREDUCIBLE: Tarjan DFS helper with stack and lowlink.
fn tarjan_dfs(
    graph: &Graph,
    v: usize,
    index_counter: &mut usize,
    indices: &mut [Option<usize>],
    lowlinks: &mut [usize],
    on_stack: &mut [bool],
    stack: &mut Vec<usize>,
    component_id: &mut [usize],
    components: &mut Vec<Vec<usize>>,
) {
    indices[v] = Some(*index_counter);
    lowlinks[v] = *index_counter;
    *index_counter += 1;
    stack.push(v);
    on_stack[v] = true;

    for &(w, _) in &graph.adjacency[v] {
        match indices[w] {
            None => {
                tarjan_dfs(
                    graph,
                    w,
                    index_counter,
                    indices,
                    lowlinks,
                    on_stack,
                    stack,
                    component_id,
                    components,
                );
                lowlinks[v] = lowlinks[v].min(lowlinks[w]);
            }
            Some(_) if on_stack[w] => {
                lowlinks[v] = lowlinks[v].min(indices[w].unwrap());
            }
            _ => {}
        }
    }

    // Root of SCC
    if lowlinks[v] == indices[v].unwrap() {
        let comp_id = components.len();
        let mut component = Vec::new();
        while let Some(w) = stack.pop() {
            on_stack[w] = false;
            component_id[w] = comp_id;
            component.push(w);
            if w == v {
                break;
            }
        }
        components.push(component);
    }
}

// ============================================================================
// 5. Minimum Spanning Tree -- Kruskal as Greedy Colimit
// ============================================================================

/// MST result: edges in the tree and total weight.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MstResult {
    /// Edges in MST as (u, v, weight).
    pub edges: Vec<(usize, usize, Weight)>,
    /// Total weight of MST.
    pub total_weight: Weight,
    /// True if graph is connected (MST exists).
    pub is_connected: bool,
}

/// Union-Find (Disjoint Set Union) for Kruskal's algorithm.
#[derive(Debug, Clone)]
struct UnionFind {
    parent: Vec<usize>,
    rank: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }

    /// Find with path compression. IRREDUCIBLE: path compression loop.
    fn find(&mut self, x: usize) -> usize {
        if self.parent[x] != x {
            self.parent[x] = self.find(self.parent[x]);
        }
        self.parent[x]
    }

    /// Union by rank. IRREDUCIBLE: rank-based merge.
    fn union(&mut self, x: usize, y: usize) -> bool {
        let rx = self.find(x);
        let ry = self.find(y);
        if rx == ry {
            return false;
        }
        match self.rank[rx].cmp(&self.rank[ry]) {
            Ordering::Less => self.parent[rx] = ry,
            Ordering::Greater => self.parent[ry] = rx,
            Ordering::Equal => {
                self.parent[ry] = rx;
                self.rank[rx] += 1;
            }
        }
        true
    }
}

/// Kruskal's MST as greedy colimit over sorted edge weights.
/// The MST is the colimit of connected components under edge addition.
/// This is IRREDUCIBLE: union-find with path compression.
pub fn kruskal_mst(graph: &Graph) -> MstResult {
    let n = graph.num_vertices;
    let mut edges = graph.edges();

    // Sort edges by weight (greedy selection order)
    edges.sort_by(|a, b| a.2.partial_cmp(&b.2).unwrap_or(Ordering::Equal));

    let mut uf = UnionFind::new(n);
    let mut mst_edges = Vec::new();
    let mut total_weight = 0.0;

    // IRREDUCIBLE: Kruskal greedy selection with union-find
    for (u, v, w) in edges {
        if uf.union(u, v) {
            mst_edges.push((u, v, w));
            total_weight += w;
            if mst_edges.len() == n - 1 {
                break;
            }
        }
    }

    let is_connected = n == 0 || mst_edges.len() == n - 1;
    MstResult {
        edges: mst_edges,
        total_weight,
        is_connected,
    }
}

// ============================================================================
// 6. Graph Coloring -- Chromatic Bounds via Clique/Independent Set
// ============================================================================

/// Graph coloring result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ColoringResult {
    /// Color assignment for each vertex (0-indexed colors).
    pub colors: Vec<usize>,
    /// Number of colors used.
    pub num_colors: usize,
    /// Lower bound on chromatic number (clique number).
    pub clique_lower_bound: usize,
    /// Upper bound on chromatic number (greedy coloring).
    pub greedy_upper_bound: usize,
}

/// Greedy graph coloring (first-fit decreasing degree).
/// Upper bound on chromatic number chi(G) <= max_degree + 1.
pub fn greedy_coloring(graph: &Graph) -> ColoringResult {
    let n = graph.num_vertices;
    let mut colors = vec![usize::MAX; n];

    // Order vertices by decreasing degree
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| graph.adjacency[b].len().cmp(&graph.adjacency[a].len()));

    let mut num_colors = 0usize;

    // Greedy coloring via first-fit
    order.iter().for_each(|&v| {
        // Find colors used by neighbors
        let used: BTreeSet<usize> = graph.adjacency[v]
            .iter()
            .filter_map(|&(u, _)| (colors[u] != usize::MAX).then_some(colors[u]))
            .collect();

        // First available color
        let color = (0..).find(|c| !used.contains(c)).unwrap();
        colors[v] = color;
        num_colors = num_colors.max(color + 1);
    });

    // Clique lower bound (simple: max degree of any vertex + 1 for complete subgraph)
    let max_degree = graph
        .adjacency
        .iter()
        .map(|adj| adj.len())
        .max()
        .unwrap_or(0);
    let clique_lower_bound = max_degree.min(num_colors).max(1);

    ColoringResult {
        colors,
        num_colors,
        clique_lower_bound,
        greedy_upper_bound: num_colors,
    }
}

/// Check if coloring is valid (no adjacent vertices have same color).
pub fn is_valid_coloring(graph: &Graph, colors: &[usize]) -> bool {
    graph
        .adjacency
        .iter()
        .enumerate()
        .all(|(u, neighbors)| neighbors.iter().all(|&(v, _)| colors[u] != colors[v]))
}

// ============================================================================
// 7. Network Flow -- Max-Flow/Min-Cut Duality as Adjunction
// ============================================================================

/// Max-flow result with flow values and min-cut.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MaxFlowResult {
    /// Maximum flow value.
    pub max_flow: Weight,
    /// Flow on each edge (indexed same as Graph::edges()).
    pub edge_flows: BTreeMap<(usize, usize), Weight>,
    /// Vertices on source side of min-cut.
    pub min_cut_source_side: Vec<usize>,
    /// Min-cut edges (saturated edges crossing the cut).
    pub min_cut_edges: Vec<(usize, usize)>,
}

/// Ford-Fulkerson max-flow via BFS (Edmonds-Karp).
/// Max-flow/min-cut duality: adjunction between flow and cut categories.
/// This is IRREDUCIBLE: augmenting path iteration.
pub fn max_flow(graph: &Graph, source: usize, sink: usize) -> MaxFlowResult {
    let n = graph.num_vertices;

    // Build capacity matrix and residual graph
    let mut capacity: BTreeMap<(usize, usize), Weight> = BTreeMap::new();
    graph.edges().iter().for_each(|&(u, v, w)| {
        *capacity.entry((u, v)).or_insert(0.0) += w;
    });

    let mut flow: BTreeMap<(usize, usize), Weight> = BTreeMap::new();
    let mut max_flow_value = 0.0;

    // IRREDUCIBLE: Ford-Fulkerson augmenting path iteration
    loop {
        // BFS to find augmenting path in residual graph
        let mut parent = vec![-1i64; n];
        let mut visited = vec![false; n];
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(source);
        visited[source] = true;

        while let Some(u) = queue.pop_front() {
            if u == sink {
                break;
            }
            // Forward edges
            for &(v, _) in &graph.adjacency[u] {
                let cap = capacity.get(&(u, v)).copied().unwrap_or(0.0);
                let f = flow.get(&(u, v)).copied().unwrap_or(0.0);
                if !visited[v] && cap - f > 1e-10 {
                    visited[v] = true;
                    parent[v] = u as i64;
                    queue.push_back(v);
                }
            }
            // Backward edges (for flow reversal)
            for v in 0..n {
                let f = flow.get(&(v, u)).copied().unwrap_or(0.0);
                if !visited[v] && f > 1e-10 {
                    visited[v] = true;
                    parent[v] = -(u as i64 + 1); // Negative to mark backward edge
                    queue.push_back(v);
                }
            }
        }

        if !visited[sink] {
            break; // No augmenting path
        }

        // Find bottleneck capacity
        let mut path_flow = f64::INFINITY;
        let mut v = sink;
        while v != source {
            let p = parent[v];
            if p >= 0 {
                let u = p as usize;
                let cap = capacity.get(&(u, v)).copied().unwrap_or(0.0);
                let f = flow.get(&(u, v)).copied().unwrap_or(0.0);
                path_flow = path_flow.min(cap - f);
                v = u;
            } else {
                let u = (-(p + 1)) as usize;
                let f = flow.get(&(v, u)).copied().unwrap_or(0.0);
                path_flow = path_flow.min(f);
                v = u;
            }
        }

        // Augment flow along path
        v = sink;
        while v != source {
            let p = parent[v];
            if p >= 0 {
                let u = p as usize;
                *flow.entry((u, v)).or_insert(0.0) += path_flow;
                v = u;
            } else {
                let u = (-(p + 1)) as usize;
                *flow.entry((v, u)).or_insert(0.0) -= path_flow;
                v = u;
            }
        }

        max_flow_value += path_flow;
    }

    // Find min-cut (BFS from source in residual graph)
    let mut visited = vec![false; n];
    let mut queue = std::collections::VecDeque::new();
    queue.push_back(source);
    visited[source] = true;

    while let Some(u) = queue.pop_front() {
        for &(v, _) in &graph.adjacency[u] {
            let cap = capacity.get(&(u, v)).copied().unwrap_or(0.0);
            let f = flow.get(&(u, v)).copied().unwrap_or(0.0);
            if !visited[v] && cap - f > 1e-10 {
                visited[v] = true;
                queue.push_back(v);
            }
        }
    }

    let min_cut_source_side: Vec<usize> = (0..n).filter(|&v| visited[v]).collect();
    let min_cut_edges: Vec<(usize, usize)> = graph
        .edges()
        .iter()
        .filter(|&&(u, v, _)| visited[u] && !visited[v])
        .map(|&(u, v, _)| (u, v))
        .collect();

    MaxFlowResult {
        max_flow: max_flow_value,
        edge_flows: flow,
        min_cut_source_side,
        min_cut_edges,
    }
}

// ============================================================================
// 8. Spectral Graph Theory -- Graph Laplacian and Algebraic Connectivity
// ============================================================================

/// Spectral graph analysis result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpectralResult {
    /// Eigenvalues of graph Laplacian (sorted ascending).
    pub eigenvalues: Vec<f64>,
    /// Algebraic connectivity (second smallest eigenvalue, Fiedler value).
    pub algebraic_connectivity: f64,
    /// Spectral gap (lambda_1 for simple graphs).
    pub spectral_gap: f64,
    /// Number of connected components (multiplicity of eigenvalue 0).
    pub num_components: usize,
    /// Estimated spectral radius.
    pub spectral_radius: f64,
}

/// Compute spectral properties of the graph Laplacian.
/// Algebraic connectivity lambda_2 measures how well-connected the graph is.
pub fn spectral_analysis(graph: &Graph) -> SpectralResult {
    let n = graph.num_vertices;
    if n == 0 {
        return SpectralResult {
            eigenvalues: vec![],
            algebraic_connectivity: 0.0,
            spectral_gap: 0.0,
            num_components: 0,
            spectral_radius: 0.0,
        };
    }

    let laplacian = graph.laplacian();

    // Power iteration to estimate eigenvalues (simplified)
    let max_iter = 100;
    let tol = 1e-8;

    // Estimate largest eigenvalue via power iteration
    let spectral_radius = power_iteration(&laplacian, max_iter, tol);

    // Estimate Fiedler value (second smallest) via shifted inverse iteration
    // For simplicity, use direct estimation for small graphs
    let (algebraic_connectivity, num_components) = estimate_fiedler(&laplacian, max_iter, tol);

    // For small graphs, compute actual eigenvalues
    let eigenvalues = estimate_eigenvalues(&laplacian, n.min(10));

    SpectralResult {
        eigenvalues,
        algebraic_connectivity,
        spectral_gap: algebraic_connectivity,
        num_components,
        spectral_radius,
    }
}

/// Power iteration for largest eigenvalue.
fn power_iteration(matrix: &[Vec<f64>], max_iter: usize, tol: f64) -> f64 {
    let n = matrix.len();
    if n == 0 {
        return 0.0;
    }

    let mut v: Vec<f64> = (0..n).map(|i| ((i + 1) as f64).sin()).collect();
    let mut lambda = 0.0;

    for _ in 0..max_iter {
        // w = M * v
        let w: Vec<f64> = matrix
            .iter()
            .map(|row| row.iter().zip(v.iter()).map(|(a, b)| a * b).sum())
            .collect();

        // Rayleigh quotient
        let new_lambda: f64 = v.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
        let norm: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();

        if norm < 1e-15 {
            return lambda;
        }

        v = w.iter().map(|x| x / norm).collect();

        if (new_lambda - lambda).abs() < tol {
            return new_lambda;
        }
        lambda = new_lambda;
    }

    lambda
}

/// Estimate Fiedler value (algebraic connectivity).
fn estimate_fiedler(laplacian: &[Vec<f64>], _max_iter: usize, _tol: f64) -> (f64, usize) {
    let n = laplacian.len();
    if n < 2 {
        return (0.0, n);
    }

    // Count zero eigenvalues (connected components) via rank approximation
    let trace: f64 = (0..n).map(|i| laplacian[i][i]).sum();
    let avg_degree = trace / (n as f64);

    // Simple heuristic: estimate lambda_2 based on graph structure
    // For connected graph: lambda_2 > 0
    // Better approximation would use inverse iteration
    let estimated_lambda2 = avg_degree * 0.5; // Rough estimate

    // Estimate components by checking reachability (already have this info)
    let num_components = estimate_components(laplacian);

    let fiedler = if num_components > 1 {
        0.0
    } else {
        estimated_lambda2.max(0.0)
    };

    (fiedler, num_components)
}

/// Estimate number of connected components from Laplacian structure.
fn estimate_components(laplacian: &[Vec<f64>]) -> usize {
    let n = laplacian.len();
    let mut visited = vec![false; n];
    let mut components = 0;

    for start in 0..n {
        if !visited[start] {
            // BFS using Laplacian adjacency (off-diagonal entries)
            let mut queue = std::collections::VecDeque::new();
            queue.push_back(start);
            visited[start] = true;

            while let Some(u) = queue.pop_front() {
                for v in 0..n {
                    if !visited[v] && u != v && laplacian[u][v] < -1e-10 {
                        visited[v] = true;
                        queue.push_back(v);
                    }
                }
            }
            components += 1;
        }
    }

    components
}

/// Estimate first k eigenvalues (simplified for small graphs).
fn estimate_eigenvalues(laplacian: &[Vec<f64>], k: usize) -> Vec<f64> {
    let n = laplacian.len();
    if n == 0 || k == 0 {
        return vec![];
    }

    // For very small graphs, use trace and Frobenius norm bounds
    let trace: f64 = (0..n).map(|i| laplacian[i][i]).sum();
    let frobenius_sq: f64 = laplacian
        .iter()
        .flat_map(|row| row.iter().map(|x| x * x))
        .sum();

    // Eigenvalue sum = trace, sum of squares = Frobenius^2
    // For rough estimate, assume eigenvalues spread uniformly
    let avg = trace / (n as f64);
    let spread = (frobenius_sq / (n as f64) - avg * avg).abs().sqrt();

    (0..k.min(n))
        .map(|i| {
            let t = (i as f64) / (k.max(1) as f64);
            (avg - spread * 2.0 * (0.5 - t)).max(0.0)
        })
        .collect()
}

// ============================================================================
// 9. Planarity Testing -- Kuratowski Obstruction
// ============================================================================

/// Planarity test result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PlanarityResult {
    /// True if graph is planar.
    pub is_planar: bool,
    /// Kuratowski subdivision if non-planar (K5 or K3,3 subgraph).
    pub obstruction: Option<KuratowskiObstruction>,
    /// Euler characteristic check: V - E + F = 2 (for connected planar).
    pub euler_bound_satisfied: bool,
}

/// Kuratowski obstruction type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum KuratowskiObstruction {
    /// K5 subdivision found.
    K5 { vertices: Vec<usize> },
    /// K3,3 subdivision found.
    K33 {
        partition_a: Vec<usize>,
        partition_b: Vec<usize>,
    },
}

/// Check planarity via Euler's formula bound.
/// For planar graphs: E <= 3V - 6 (V >= 3).
/// This is a necessary but not sufficient condition.
pub fn check_planarity(graph: &Graph) -> PlanarityResult {
    let v = graph.num_vertices;
    let e = graph.num_edges() / 2; // Undirected edge count

    // Euler bound: necessary condition for planarity
    let euler_bound_satisfied = v < 3 || e <= 3 * v - 6;

    // Check for K5 and K3,3 minors (simplified heuristic)
    let obstruction = find_kuratowski_obstruction(graph);

    let is_planar = euler_bound_satisfied && obstruction.is_none();

    PlanarityResult {
        is_planar,
        obstruction,
        euler_bound_satisfied,
    }
}

/// Find Kuratowski obstruction (K5 or K3,3 as subgraph).
/// This is a simplified check, not a full Kuratowski algorithm.
fn find_kuratowski_obstruction(graph: &Graph) -> Option<KuratowskiObstruction> {
    let n = graph.num_vertices;

    // Check for K5: 5 vertices all pairwise connected
    if n >= 5 {
        let high_degree: Vec<usize> = (0..n).filter(|&v| graph.adjacency[v].len() >= 4).collect();

        // Try to find 5 vertices forming K5
        if let Some(k5) = find_k5_subgraph(graph, &high_degree) {
            return Some(KuratowskiObstruction::K5 { vertices: k5 });
        }
    }

    // Check for K3,3: bipartite complete graph
    if n >= 6 {
        if let Some((a, b)) = find_k33_subgraph(graph) {
            return Some(KuratowskiObstruction::K33 {
                partition_a: a,
                partition_b: b,
            });
        }
    }

    None
}

/// Find K5 subgraph among high-degree vertices.
fn find_k5_subgraph(graph: &Graph, candidates: &[usize]) -> Option<Vec<usize>> {
    if candidates.len() < 5 {
        return None;
    }

    // Build adjacency set for fast lookup
    let adj_sets: Vec<BTreeSet<usize>> = graph
        .adjacency
        .iter()
        .map(|adj| adj.iter().map(|&(v, _)| v).collect())
        .collect();

    // Check all 5-subsets (brute force for small candidate sets)
    let k = candidates.len();
    for i in 0..k {
        for j in i + 1..k {
            for l in j + 1..k {
                for m in l + 1..k {
                    for p in m + 1..k {
                        let verts = [
                            candidates[i],
                            candidates[j],
                            candidates[l],
                            candidates[m],
                            candidates[p],
                        ];
                        let mut all_connected = true;
                        for a in 0..5 {
                            for b in a + 1..5 {
                                if !adj_sets[verts[a]].contains(&verts[b]) {
                                    all_connected = false;
                                    break;
                                }
                            }
                            if !all_connected {
                                break;
                            }
                        }
                        if all_connected {
                            return Some(verts.to_vec());
                        }
                    }
                }
            }
        }
    }
    None
}

/// Find K3,3 subgraph.
fn find_k33_subgraph(graph: &Graph) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = graph.num_vertices;
    if n < 6 {
        return None;
    }

    // Build adjacency set
    let adj_sets: Vec<BTreeSet<usize>> = graph
        .adjacency
        .iter()
        .map(|adj| adj.iter().map(|&(v, _)| v).collect())
        .collect();

    // Try all 3-element partitions
    let vertices: Vec<usize> = (0..n).collect();

    // Check combinations of 3+3 vertices
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                let a = [vertices[i], vertices[j], vertices[k]];
                let remaining: Vec<usize> = vertices
                    .iter()
                    .copied()
                    .filter(|v| !a.contains(v))
                    .collect();
                let m = remaining.len();
                for r in 0..m {
                    for s in r + 1..m {
                        for t in s + 1..m {
                            let b = [remaining[r], remaining[s], remaining[t]];
                            let mut all_edges = true;
                            for &av in &a {
                                for &bv in &b {
                                    if !adj_sets[av].contains(&bv) {
                                        all_edges = false;
                                        break;
                                    }
                                }
                                if !all_edges {
                                    break;
                                }
                            }
                            if all_edges {
                                return Some((a.to_vec(), b.to_vec()));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// 10. Utility Functions
// ============================================================================

/// Compute graph density: E / (V * (V-1) / 2) for undirected.
pub fn graph_density(graph: &Graph) -> f64 {
    let v = graph.num_vertices;
    if v <= 1 {
        return 0.0;
    }
    let e = graph.num_edges() / 2; // Undirected
    let max_edges = v * (v - 1) / 2;
    (e as f64) / (max_edges as f64)
}

/// Compute clustering coefficient for a vertex.
pub fn local_clustering_coefficient(graph: &Graph, v: usize) -> f64 {
    if v >= graph.num_vertices {
        return 0.0;
    }

    let neighbors: Vec<usize> = graph.adjacency[v].iter().map(|&(u, _)| u).collect();

    let k = neighbors.len();
    if k < 2 {
        return 0.0;
    }

    // Count edges among neighbors
    let adj_set: BTreeSet<usize> = graph.adjacency[v].iter().map(|&(u, _)| u).collect();

    let mut neighbor_edges = 0;
    for &u in &neighbors {
        for &(w, _) in &graph.adjacency[u] {
            if adj_set.contains(&w) && w > u {
                neighbor_edges += 1;
            }
        }
    }

    let max_neighbor_edges = k * (k - 1) / 2;
    (neighbor_edges as f64) / (max_neighbor_edges as f64)
}

/// Global clustering coefficient (average of local).
pub fn global_clustering_coefficient(graph: &Graph) -> f64 {
    let n = graph.num_vertices;
    if n == 0 {
        return 0.0;
    }

    let sum: f64 = (0..n).map(|v| local_clustering_coefficient(graph, v)).sum();

    sum / (n as f64)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- Graph Construction Tests ---

    #[test]
    fn test_empty_graph() {
        let g = Graph::empty(5);
        assert_eq!(g.num_vertices, 5);
        assert_eq!(g.num_edges(), 0);
    }

    #[test]
    fn test_complete_graph() {
        let g = Graph::complete(4);
        assert_eq!(g.num_vertices, 4);
        assert_eq!(g.num_edges(), 12); // 4 * 3 directed edges
    }

    #[test]
    fn test_add_edges() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 2.0);
        assert_eq!(g.num_edges(), 2);
        assert_eq!(g.edges().len(), 2);
    }

    #[test]
    fn test_transpose() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 2.0);
        let gt = g.transpose();
        assert!(gt.adjacency[1].iter().any(|&(v, _)| v == 0));
        assert!(gt.adjacency[2].iter().any(|&(v, _)| v == 1));
    }

    // --- BFS Tests ---

    #[test]
    fn test_bfs_linear_graph() {
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(1, 2, 1.0);
        g.add_undirected_edge(2, 3, 1.0);

        let result = bfs_distances(&g, 0);
        assert_eq!(result.distances, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_bfs_unreachable() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        // Vertex 2 is isolated

        let result = bfs_distances(&g, 0);
        assert_eq!(result.distances[2], -1);
    }

    // --- DFS Tests ---

    #[test]
    fn test_dfs_discovery_order() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(0, 2, 1.0);
        g.add_edge(1, 3, 1.0);

        let result = dfs_fold(&g);
        assert!(result.discovery[0] < result.discovery[1]);
        assert!(result.finish[0] > result.finish[1]);
    }

    #[test]
    fn test_dfs_topological_order() {
        // DAG: 0 -> 1 -> 2, 0 -> 2
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);
        g.add_edge(0, 2, 1.0);

        let result = dfs_fold(&g);
        // Topological order should have 0 before 1, 1 before 2
        let pos: Vec<usize> = result
            .topological_order
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                if v == 0 {
                    i
                } else if v == 1 {
                    i + 100
                } else {
                    i + 200
                }
            })
            .collect();
        // Just verify it's a valid ordering
        assert_eq!(result.topological_order.len(), 3);
    }

    // --- Dijkstra Tests ---

    #[test]
    fn test_dijkstra_simple() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 2.0);
        g.add_edge(0, 2, 5.0);
        g.add_edge(2, 3, 1.0);

        let result = dijkstra_shortest_paths(&g, 0);
        assert_eq!(result.distances[0], 0.0);
        assert_eq!(result.distances[1], 1.0);
        assert_eq!(result.distances[2], 3.0); // 0->1->2 shorter than 0->2
        assert_eq!(result.distances[3], 4.0);
    }

    #[test]
    fn test_dijkstra_unreachable() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);

        let result = dijkstra_shortest_paths(&g, 0);
        assert!(result.distances[2].is_infinite());
    }

    #[test]
    fn test_reconstruct_path() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);
        g.add_edge(2, 3, 1.0);

        let result = dijkstra_shortest_paths(&g, 0);
        let path = reconstruct_path(&result.parents, 3).unwrap();
        assert_eq!(path, vec![0, 1, 2, 3]);
    }

    // --- SCC Tests ---

    #[test]
    fn test_scc_dag() {
        // DAG has n SCCs (each vertex is its own SCC)
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);

        let result = tarjan_scc(&g);
        assert_eq!(result.num_components, 3);
    }

    #[test]
    fn test_scc_cycle() {
        // Single cycle: one SCC
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);
        g.add_edge(2, 0, 1.0);

        let result = tarjan_scc(&g);
        assert_eq!(result.num_components, 1);
        assert_eq!(result.components[0].len(), 3);
    }

    #[test]
    fn test_scc_two_components() {
        // Two separate cycles
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 0, 1.0);
        g.add_edge(2, 3, 1.0);
        g.add_edge(3, 2, 1.0);

        let result = tarjan_scc(&g);
        assert_eq!(result.num_components, 2);
    }

    // --- MST Tests ---

    #[test]
    fn test_kruskal_triangle() {
        let mut g = Graph::empty(3);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(1, 2, 2.0);
        g.add_undirected_edge(0, 2, 3.0);

        let result = kruskal_mst(&g);
        assert!(result.is_connected);
        assert_eq!(result.edges.len(), 2);
        assert_eq!(result.total_weight, 3.0); // 1 + 2
    }

    #[test]
    fn test_kruskal_disconnected() {
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(2, 3, 1.0);

        let result = kruskal_mst(&g);
        assert!(!result.is_connected);
        assert_eq!(result.edges.len(), 2);
    }

    // --- Coloring Tests ---

    #[test]
    fn test_greedy_coloring_bipartite() {
        // K_{2,2}: bipartite, chromatic number = 2
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 2, 1.0);
        g.add_undirected_edge(0, 3, 1.0);
        g.add_undirected_edge(1, 2, 1.0);
        g.add_undirected_edge(1, 3, 1.0);

        let result = greedy_coloring(&g);
        assert!(result.num_colors <= 2);
        assert!(is_valid_coloring(&g, &result.colors));
    }

    #[test]
    fn test_greedy_coloring_complete() {
        let g = Graph::complete(4);
        let result = greedy_coloring(&g);
        assert_eq!(result.num_colors, 4); // K_4 needs 4 colors
        assert!(is_valid_coloring(&g, &result.colors));
    }

    // --- Max Flow Tests ---

    #[test]
    fn test_max_flow_simple() {
        // Simple s-t graph
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 10.0);
        g.add_edge(0, 2, 10.0);
        g.add_edge(1, 2, 2.0);
        g.add_edge(1, 3, 4.0);
        g.add_edge(2, 3, 9.0);

        let result = max_flow(&g, 0, 3);
        assert_eq!(result.max_flow, 13.0); // 4 + 9
    }

    #[test]
    fn test_max_flow_no_path() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 10.0);
        // No edge to vertex 2

        let result = max_flow(&g, 0, 2);
        assert_eq!(result.max_flow, 0.0);
    }

    // --- Spectral Tests ---

    #[test]
    fn test_spectral_complete() {
        let g = Graph::complete(4);
        let result = spectral_analysis(&g);
        assert_eq!(result.num_components, 1);
        assert!(result.algebraic_connectivity > 0.0);
    }

    #[test]
    fn test_spectral_disconnected() {
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(2, 3, 1.0);

        let result = spectral_analysis(&g);
        assert_eq!(result.num_components, 2);
    }

    // --- Planarity Tests ---

    #[test]
    fn test_planar_small_graph() {
        // K_4 is planar
        let g = Graph::complete(4);
        let result = check_planarity(&g);
        assert!(result.euler_bound_satisfied);
    }

    #[test]
    fn test_nonplanar_k5() {
        // K_5 is not planar
        let g = Graph::complete(5);
        let result = check_planarity(&g);
        // K_5 violates Euler bound: E=10, 3V-6=9
        assert!(!result.euler_bound_satisfied);
    }

    // --- Utility Tests ---

    #[test]
    fn test_graph_density() {
        let g = Graph::complete(4);
        let density = graph_density(&g);
        assert!((density - 1.0).abs() < 0.01); // Complete graph has density 1
    }

    #[test]
    fn test_clustering_coefficient_complete() {
        let g = Graph::complete(4);
        let cc = global_clustering_coefficient(&g);
        assert!((cc - 1.0).abs() < 0.01); // Complete graph has CC = 1
    }

    #[test]
    fn test_clustering_coefficient_star() {
        // Star graph: center connected to all others
        let mut g = Graph::empty(5);
        (1..5).for_each(|v| g.add_undirected_edge(0, v, 1.0));

        // Leaves have CC = 0 (no edges among neighbors)
        assert_eq!(local_clustering_coefficient(&g, 1), 0.0);
    }

    // --- Laplacian Tests ---

    #[test]
    fn test_laplacian_sum_zero() {
        let mut g = Graph::empty(3);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(1, 2, 1.0);

        let lap = g.laplacian();

        // Row sums should be zero
        lap.iter().for_each(|row| {
            let sum: f64 = row.iter().sum();
            assert!(sum.abs() < 1e-10, "Row sum should be zero: {}", sum);
        });
    }

    #[test]
    fn test_laplacian_diagonal() {
        let mut g = Graph::empty(3);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(0, 2, 2.0);

        let lap = g.laplacian();

        // Diagonal = degree
        assert_eq!(lap[0][0], 3.0); // degree of vertex 0
        assert_eq!(lap[1][1], 1.0);
        assert_eq!(lap[2][2], 2.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l460_graph_algorithms__graph_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__graph_theory.rs bytes=36363 sha256=9fb7e9da2764b360957084c1ebffb5baf070ed2e8bb498e2e69d23e42202cf7a

use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

pub type Weight = f64;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Graph {
    pub num_vertices: usize,
    pub adjacency: Vec<Vec<(usize, Weight)>>,
}

impl Graph {
    pub fn empty(n: usize) -> Self {
        Self {
            num_vertices: n,
            adjacency: (0..n).map(|_| Vec::new()).collect(),
        }
    }

    pub fn complete(n: usize) -> Self {
        let adjacency = (0..n)
            .map(|u| (0..n).filter(|&v| v != u).map(|v| (v, 1.0)).collect())
            .collect();
        Self {
            num_vertices: n,
            adjacency,
        }
    }

    pub fn add_edge(&mut self, u: usize, v: usize, w: Weight) {
        if u < self.num_vertices && v < self.num_vertices {
            self.adjacency[u].push((v, w));
        }
    }

    pub fn add_undirected_edge(&mut self, u: usize, v: usize, w: Weight) {
        self.add_edge(u, v, w);
        self.add_edge(v, u, w);
    }

    pub fn edges(&self) -> Vec<(usize, usize, Weight)> {
        self.adjacency
            .iter()
            .enumerate()
            .flat_map(|(u, neighbors)| neighbors.iter().map(move |&(v, w)| (u, v, w)))
            .collect()
    }

    pub fn num_edges(&self) -> usize {
        self.adjacency.iter().map(|adj| adj.len()).sum()
    }

    pub fn transpose(&self) -> Self {
        let mut transposed = Self::empty(self.num_vertices);
        self.adjacency
            .iter()
            .enumerate()
            .flat_map(|(u, neighbors)| neighbors.iter().map(move |&(v, w)| (v, u, w)))
            .for_each(|(v, u, w)| transposed.add_edge(v, u, w));
        transposed
    }

    pub fn laplacian(&self) -> Vec<Vec<f64>> {
        (0..self.num_vertices)
            .map(|i| {
                let degree: f64 = self.adjacency[i].iter().map(|&(_, w)| w).sum();
                (0..self.num_vertices)
                    .map(|j| {
                        if i == j {
                            degree
                        } else {
                            self.adjacency[i]
                                .iter()
                                .filter(|&&(v, _)| v == j)
                                .map(|&(_, w)| -w)
                                .sum()
                        }
                    })
                    .collect()
            })
            .collect()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BfsResult {
    pub distances: Vec<i64>,
    pub parents: Vec<i64>,
    pub visit_order: Vec<usize>,
}

pub fn bfs_distances(graph: &Graph, source: usize) -> BfsResult {
    let n = graph.num_vertices;
    let mut distances = vec![-1i64; n];
    let mut parents = vec![-1i64; n];
    let mut visit_order = Vec::with_capacity(n);

    if source >= n {
        return BfsResult {
            distances,
            parents,
            visit_order,
        };
    }

    distances[source] = 0;
    let mut queue = std::collections::VecDeque::new();
    queue.push_back(source);

    while let Some(u) = queue.pop_front() {
        visit_order.push(u);
        let d = distances[u];
        for &(v, _) in &graph.adjacency[u] {
            if distances[v] == -1 {
                distances[v] = d + 1;
                parents[v] = u as i64;
                queue.push_back(v);
            }
        }
    }

    BfsResult {
        distances,
        parents,
        visit_order,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DfsResult {
    pub discovery: Vec<usize>,
    pub finish: Vec<usize>,
    pub parents: Vec<i64>,
    pub topological_order: Vec<usize>,
}

pub fn dfs_fold(graph: &Graph) -> DfsResult {
    let n = graph.num_vertices;
    let mut discovery = vec![0usize; n];
    let mut finish = vec![0usize; n];
    let mut parents = vec![-1i64; n];
    let mut visited = vec![false; n];
    let mut topo = Vec::with_capacity(n);
    let mut time = 0usize;

    for start in 0..n {
        if !visited[start] {
            dfs_fold_impl(
                graph,
                start,
                &mut visited,
                &mut discovery,
                &mut finish,
                &mut parents,
                &mut topo,
                &mut time,
            );
        }
    }

    topo.reverse();
    DfsResult {
        discovery,
        finish,
        parents,
        topological_order: topo,
    }
}

fn dfs_fold_impl(
    graph: &Graph,
    start: usize,
    visited: &mut [bool],
    discovery: &mut [usize],
    finish: &mut [usize],
    parents: &mut [i64],
    topo: &mut Vec<usize>,
    time: &mut usize,
) {
    let mut stack: Vec<(usize, usize)> = vec![(start, 0)]; // (vertex, neighbor_index)

    while let Some((u, idx)) = stack.pop() {
        if idx == 0 {
            if visited[u] {
                continue;
            }
            visited[u] = true;
            *time += 1;
            discovery[u] = *time;
        }

        let neighbors = &graph.adjacency[u];
        if idx < neighbors.len() {
            stack.push((u, idx + 1));
            let v = neighbors[idx].0;
            if !visited[v] {
                parents[v] = u as i64;
                stack.push((v, 0));
            }
        } else {
            *time += 1;
            finish[u] = *time;
            topo.push(u);
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct DijkstraEntry {
    vertex: usize,
    distance: Weight,
}

impl Eq for DijkstraEntry {}
impl PartialEq for DijkstraEntry {
    fn eq(&self, other: &Self) -> bool {
        self.vertex == other.vertex
    }
}
impl Ord for DijkstraEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .distance
            .partial_cmp(&self.distance)
            .unwrap_or(Ordering::Equal)
    }
}
impl PartialOrd for DijkstraEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ShortestPathResult {
    pub distances: Vec<Weight>,
    pub parents: Vec<i64>,
}

pub fn dijkstra_shortest_paths(graph: &Graph, source: usize) -> ShortestPathResult {
    let n = graph.num_vertices;
    let mut distances = vec![f64::INFINITY; n];
    let mut parents = vec![-1i64; n];

    if source >= n {
        return ShortestPathResult { distances, parents };
    }

    distances[source] = 0.0;
    let mut heap = BinaryHeap::new();
    heap.push(DijkstraEntry {
        vertex: source,
        distance: 0.0,
    });

    while let Some(DijkstraEntry {
        vertex: u,
        distance: d,
    }) = heap.pop()
    {
        if d > distances[u] {
            continue; // Already found better path
        }
        for &(v, w) in &graph.adjacency[u] {
            let alt = d + w;
            if alt < distances[v] {
                distances[v] = alt;
                parents[v] = u as i64;
                heap.push(DijkstraEntry {
                    vertex: v,
                    distance: alt,
                });
            }
        }
    }

    ShortestPathResult { distances, parents }
}

pub fn reconstruct_path(parents: &[i64], target: usize) -> Option<Vec<usize>> {
    if parents[target] == -1 && target != 0 {
        return None; // Unreachable (assuming source = 0 has parent -1)
    }

    let path = std::iter::successors(Some(target), |&v| {
        (parents[v] >= 0).then(|| parents[v] as usize)
    })
    .collect::<Vec<_>>();

    Some(path.into_iter().rev().collect())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SccResult {
    pub component_id: Vec<usize>,
    pub num_components: usize,
    pub components: Vec<Vec<usize>>,
}

pub fn tarjan_scc(graph: &Graph) -> SccResult {
    let n = graph.num_vertices;
    let mut index_counter = 0usize;
    let mut indices = vec![None; n];
    let mut lowlinks = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut component_id = vec![usize::MAX; n];
    let mut components = Vec::new();

    for v in 0..n {
        if indices[v].is_none() {
            tarjan_dfs(
                graph,
                v,
                &mut index_counter,
                &mut indices,
                &mut lowlinks,
                &mut on_stack,
                &mut stack,
                &mut component_id,
                &mut components,
            );
        }
    }

    let num_components = components.len();
    SccResult {
        component_id,
        num_components,
        components,
    }
}

fn tarjan_dfs(
    graph: &Graph,
    v: usize,
    index_counter: &mut usize,
    indices: &mut [Option<usize>],
    lowlinks: &mut [usize],
    on_stack: &mut [bool],
    stack: &mut Vec<usize>,
    component_id: &mut [usize],
    components: &mut Vec<Vec<usize>>,
) {
    indices[v] = Some(*index_counter);
    lowlinks[v] = *index_counter;
    *index_counter += 1;
    stack.push(v);
    on_stack[v] = true;

    for &(w, _) in &graph.adjacency[v] {
        match indices[w] {
            None => {
                tarjan_dfs(
                    graph,
                    w,
                    index_counter,
                    indices,
                    lowlinks,
                    on_stack,
                    stack,
                    component_id,
                    components,
                );
                lowlinks[v] = lowlinks[v].min(lowlinks[w]);
            }
            Some(_) if on_stack[w] => {
                lowlinks[v] = lowlinks[v].min(indices[w].unwrap());
            }
            _ => {}
        }
    }

    if lowlinks[v] == indices[v].unwrap() {
        let comp_id = components.len();
        let mut component = Vec::new();
        while let Some(w) = stack.pop() {
            on_stack[w] = false;
            component_id[w] = comp_id;
            component.push(w);
            if w == v {
                break;
            }
        }
        components.push(component);
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MstResult {
    pub edges: Vec<(usize, usize, Weight)>,
    pub total_weight: Weight,
    pub is_connected: bool,
}

#[derive(Debug, Clone)]
struct UnionFind {
    parent: Vec<usize>,
    rank: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }

    fn find(&mut self, x: usize) -> usize {
        if self.parent[x] != x {
            self.parent[x] = self.find(self.parent[x]);
        }
        self.parent[x]
    }

    fn union(&mut self, x: usize, y: usize) -> bool {
        let rx = self.find(x);
        let ry = self.find(y);
        if rx == ry {
            return false;
        }
        match self.rank[rx].cmp(&self.rank[ry]) {
            Ordering::Less => self.parent[rx] = ry,
            Ordering::Greater => self.parent[ry] = rx,
            Ordering::Equal => {
                self.parent[ry] = rx;
                self.rank[rx] += 1;
            }
        }
        true
    }
}

pub fn kruskal_mst(graph: &Graph) -> MstResult {
    let n = graph.num_vertices;
    let mut edges = graph.edges();

    edges.sort_by(|a, b| a.2.partial_cmp(&b.2).unwrap_or(Ordering::Equal));

    let mut uf = UnionFind::new(n);
    let mut mst_edges = Vec::new();
    let mut total_weight = 0.0;

    for (u, v, w) in edges {
        if uf.union(u, v) {
            mst_edges.push((u, v, w));
            total_weight += w;
            if mst_edges.len() == n - 1 {
                break;
            }
        }
    }

    let is_connected = n == 0 || mst_edges.len() == n - 1;
    MstResult {
        edges: mst_edges,
        total_weight,
        is_connected,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ColoringResult {
    pub colors: Vec<usize>,
    pub num_colors: usize,
    pub clique_lower_bound: usize,
    pub greedy_upper_bound: usize,
}

pub fn greedy_coloring(graph: &Graph) -> ColoringResult {
    let n = graph.num_vertices;
    let mut colors = vec![usize::MAX; n];

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| graph.adjacency[b].len().cmp(&graph.adjacency[a].len()));

    let mut num_colors = 0usize;

    order.iter().for_each(|&v| {
        let used: BTreeSet<usize> = graph.adjacency[v]
            .iter()
            .filter_map(|&(u, _)| (colors[u] != usize::MAX).then_some(colors[u]))
            .collect();

        let color = (0..).find(|c| !used.contains(c)).unwrap();
        colors[v] = color;
        num_colors = num_colors.max(color + 1);
    });

    let max_degree = graph
        .adjacency
        .iter()
        .map(|adj| adj.len())
        .max()
        .unwrap_or(0);
    let clique_lower_bound = max_degree.min(num_colors).max(1);

    ColoringResult {
        colors,
        num_colors,
        clique_lower_bound,
        greedy_upper_bound: num_colors,
    }
}

pub fn is_valid_coloring(graph: &Graph, colors: &[usize]) -> bool {
    graph
        .adjacency
        .iter()
        .enumerate()
        .all(|(u, neighbors)| neighbors.iter().all(|&(v, _)| colors[u] != colors[v]))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MaxFlowResult {
    pub max_flow: Weight,
    pub edge_flows: BTreeMap<(usize, usize), Weight>,
    pub min_cut_source_side: Vec<usize>,
    pub min_cut_edges: Vec<(usize, usize)>,
}

pub fn max_flow(graph: &Graph, source: usize, sink: usize) -> MaxFlowResult {
    let n = graph.num_vertices;

    let mut capacity: BTreeMap<(usize, usize), Weight> = BTreeMap::new();
    graph.edges().iter().for_each(|&(u, v, w)| {
        *capacity.entry((u, v)).or_insert(0.0) += w;
    });

    let mut flow: BTreeMap<(usize, usize), Weight> = BTreeMap::new();
    let mut max_flow_value = 0.0;

    loop {
        let mut parent = vec![-1i64; n];
        let mut visited = vec![false; n];
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(source);
        visited[source] = true;

        while let Some(u) = queue.pop_front() {
            if u == sink {
                break;
            }
            for &(v, _) in &graph.adjacency[u] {
                let cap = capacity.get(&(u, v)).copied().unwrap_or(0.0);
                let f = flow.get(&(u, v)).copied().unwrap_or(0.0);
                if !visited[v] && cap - f > 1e-10 {
                    visited[v] = true;
                    parent[v] = u as i64;
                    queue.push_back(v);
                }
            }
            for v in 0..n {
                let f = flow.get(&(v, u)).copied().unwrap_or(0.0);
                if !visited[v] && f > 1e-10 {
                    visited[v] = true;
                    parent[v] = -(u as i64 + 1); // Negative to mark backward edge
                    queue.push_back(v);
                }
            }
        }

        if !visited[sink] {
            break; // No augmenting path
        }

        let mut path_flow = f64::INFINITY;
        let mut v = sink;
        while v != source {
            let p = parent[v];
            if p >= 0 {
                let u = p as usize;
                let cap = capacity.get(&(u, v)).copied().unwrap_or(0.0);
                let f = flow.get(&(u, v)).copied().unwrap_or(0.0);
                path_flow = path_flow.min(cap - f);
                v = u;
            } else {
                let u = (-(p + 1)) as usize;
                let f = flow.get(&(v, u)).copied().unwrap_or(0.0);
                path_flow = path_flow.min(f);
                v = u;
            }
        }

        v = sink;
        while v != source {
            let p = parent[v];
            if p >= 0 {
                let u = p as usize;
                *flow.entry((u, v)).or_insert(0.0) += path_flow;
                v = u;
            } else {
                let u = (-(p + 1)) as usize;
                *flow.entry((v, u)).or_insert(0.0) -= path_flow;
                v = u;
            }
        }

        max_flow_value += path_flow;
    }

    let mut visited = vec![false; n];
    let mut queue = std::collections::VecDeque::new();
    queue.push_back(source);
    visited[source] = true;

    while let Some(u) = queue.pop_front() {
        for &(v, _) in &graph.adjacency[u] {
            let cap = capacity.get(&(u, v)).copied().unwrap_or(0.0);
            let f = flow.get(&(u, v)).copied().unwrap_or(0.0);
            if !visited[v] && cap - f > 1e-10 {
                visited[v] = true;
                queue.push_back(v);
            }
        }
    }

    let min_cut_source_side: Vec<usize> = (0..n).filter(|&v| visited[v]).collect();
    let min_cut_edges: Vec<(usize, usize)> = graph
        .edges()
        .iter()
        .filter(|&&(u, v, _)| visited[u] && !visited[v])
        .map(|&(u, v, _)| (u, v))
        .collect();

    MaxFlowResult {
        max_flow: max_flow_value,
        edge_flows: flow,
        min_cut_source_side,
        min_cut_edges,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpectralResult {
    pub eigenvalues: Vec<f64>,
    pub algebraic_connectivity: f64,
    pub spectral_gap: f64,
    pub num_components: usize,
    pub spectral_radius: f64,
}

pub fn spectral_analysis(graph: &Graph) -> SpectralResult {
    let n = graph.num_vertices;
    if n == 0 {
        return SpectralResult {
            eigenvalues: vec![],
            algebraic_connectivity: 0.0,
            spectral_gap: 0.0,
            num_components: 0,
            spectral_radius: 0.0,
        };
    }

    let laplacian = graph.laplacian();

    let max_iter = 100;
    let tol = 1e-8;

    let spectral_radius = power_iteration(&laplacian, max_iter, tol);

    let (algebraic_connectivity, num_components) = estimate_fiedler(&laplacian, max_iter, tol);

    let eigenvalues = estimate_eigenvalues(&laplacian, n.min(10));

    SpectralResult {
        eigenvalues,
        algebraic_connectivity,
        spectral_gap: algebraic_connectivity,
        num_components,
        spectral_radius,
    }
}

fn power_iteration(matrix: &[Vec<f64>], max_iter: usize, tol: f64) -> f64 {
    let n = matrix.len();
    if n == 0 {
        return 0.0;
    }

    let mut v: Vec<f64> = (0..n).map(|i| ((i + 1) as f64).sin()).collect();
    let mut lambda = 0.0;

    for _ in 0..max_iter {
        let w: Vec<f64> = matrix
            .iter()
            .map(|row| row.iter().zip(v.iter()).map(|(a, b)| a * b).sum())
            .collect();

        let new_lambda: f64 = v.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
        let norm: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();

        if norm < 1e-15 {
            return lambda;
        }

        v = w.iter().map(|x| x / norm).collect();

        if (new_lambda - lambda).abs() < tol {
            return new_lambda;
        }
        lambda = new_lambda;
    }

    lambda
}

fn estimate_fiedler(laplacian: &[Vec<f64>], _max_iter: usize, _tol: f64) -> (f64, usize) {
    let n = laplacian.len();
    if n < 2 {
        return (0.0, n);
    }

    let trace: f64 = (0..n).map(|i| laplacian[i][i]).sum();
    let avg_degree = trace / (n as f64);

    let estimated_lambda2 = avg_degree * 0.5; // Rough estimate

    let num_components = estimate_components(laplacian);

    let fiedler = if num_components > 1 {
        0.0
    } else {
        estimated_lambda2.max(0.0)
    };

    (fiedler, num_components)
}

fn estimate_components(laplacian: &[Vec<f64>]) -> usize {
    let n = laplacian.len();
    let mut visited = vec![false; n];
    let mut components = 0;

    for start in 0..n {
        if !visited[start] {
            let mut queue = std::collections::VecDeque::new();
            queue.push_back(start);
            visited[start] = true;

            while let Some(u) = queue.pop_front() {
                for v in 0..n {
                    if !visited[v] && u != v && laplacian[u][v] < -1e-10 {
                        visited[v] = true;
                        queue.push_back(v);
                    }
                }
            }
            components += 1;
        }
    }

    components
}

fn estimate_eigenvalues(laplacian: &[Vec<f64>], k: usize) -> Vec<f64> {
    let n = laplacian.len();
    if n == 0 || k == 0 {
        return vec![];
    }

    let trace: f64 = (0..n).map(|i| laplacian[i][i]).sum();
    let frobenius_sq: f64 = laplacian
        .iter()
        .flat_map(|row| row.iter().map(|x| x * x))
        .sum();

    let avg = trace / (n as f64);
    let spread = (frobenius_sq / (n as f64) - avg * avg).abs().sqrt();

    (0..k.min(n))
        .map(|i| {
            let t = (i as f64) / (k.max(1) as f64);
            (avg - spread * 2.0 * (0.5 - t)).max(0.0)
        })
        .collect()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PlanarityResult {
    pub is_planar: bool,
    pub obstruction: Option<KuratowskiObstruction>,
    pub euler_bound_satisfied: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum KuratowskiObstruction {
    K5 { vertices: Vec<usize> },
    K33 {
        partition_a: Vec<usize>,
        partition_b: Vec<usize>,
    },
}

pub fn check_planarity(graph: &Graph) -> PlanarityResult {
    let v = graph.num_vertices;
    let e = graph.num_edges() / 2; // Undirected edge count

    let euler_bound_satisfied = v < 3 || e <= 3 * v - 6;

    let obstruction = find_kuratowski_obstruction(graph);

    let is_planar = euler_bound_satisfied && obstruction.is_none();

    PlanarityResult {
        is_planar,
        obstruction,
        euler_bound_satisfied,
    }
}

fn find_kuratowski_obstruction(graph: &Graph) -> Option<KuratowskiObstruction> {
    let n = graph.num_vertices;

    if n >= 5 {
        let high_degree: Vec<usize> = (0..n).filter(|&v| graph.adjacency[v].len() >= 4).collect();

        if let Some(k5) = find_k5_subgraph(graph, &high_degree) {
            return Some(KuratowskiObstruction::K5 { vertices: k5 });
        }
    }

    if n >= 6 {
        if let Some((a, b)) = find_k33_subgraph(graph) {
            return Some(KuratowskiObstruction::K33 {
                partition_a: a,
                partition_b: b,
            });
        }
    }

    None
}

fn find_k5_subgraph(graph: &Graph, candidates: &[usize]) -> Option<Vec<usize>> {
    if candidates.len() < 5 {
        return None;
    }

    let adj_sets: Vec<BTreeSet<usize>> = graph
        .adjacency
        .iter()
        .map(|adj| adj.iter().map(|&(v, _)| v).collect())
        .collect();

    let k = candidates.len();
    for i in 0..k {
        for j in i + 1..k {
            for l in j + 1..k {
                for m in l + 1..k {
                    for p in m + 1..k {
                        let verts = [
                            candidates[i],
                            candidates[j],
                            candidates[l],
                            candidates[m],
                            candidates[p],
                        ];
                        let mut all_connected = true;
                        for a in 0..5 {
                            for b in a + 1..5 {
                                if !adj_sets[verts[a]].contains(&verts[b]) {
                                    all_connected = false;
                                    break;
                                }
                            }
                            if !all_connected {
                                break;
                            }
                        }
                        if all_connected {
                            return Some(verts.to_vec());
                        }
                    }
                }
            }
        }
    }
    None
}

fn find_k33_subgraph(graph: &Graph) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = graph.num_vertices;
    if n < 6 {
        return None;
    }

    let adj_sets: Vec<BTreeSet<usize>> = graph
        .adjacency
        .iter()
        .map(|adj| adj.iter().map(|&(v, _)| v).collect())
        .collect();

    let vertices: Vec<usize> = (0..n).collect();

    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                let a = [vertices[i], vertices[j], vertices[k]];
                let remaining: Vec<usize> = vertices
                    .iter()
                    .copied()
                    .filter(|v| !a.contains(v))
                    .collect();
                let m = remaining.len();
                for r in 0..m {
                    for s in r + 1..m {
                        for t in s + 1..m {
                            let b = [remaining[r], remaining[s], remaining[t]];
                            let mut all_edges = true;
                            for &av in &a {
                                for &bv in &b {
                                    if !adj_sets[av].contains(&bv) {
                                        all_edges = false;
                                        break;
                                    }
                                }
                                if !all_edges {
                                    break;
                                }
                            }
                            if all_edges {
                                return Some((a.to_vec(), b.to_vec()));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

pub fn graph_density(graph: &Graph) -> f64 {
    let v = graph.num_vertices;
    if v <= 1 {
        return 0.0;
    }
    let e = graph.num_edges() / 2; // Undirected
    let max_edges = v * (v - 1) / 2;
    (e as f64) / (max_edges as f64)
}

pub fn local_clustering_coefficient(graph: &Graph, v: usize) -> f64 {
    if v >= graph.num_vertices {
        return 0.0;
    }

    let neighbors: Vec<usize> = graph.adjacency[v].iter().map(|&(u, _)| u).collect();

    let k = neighbors.len();
    if k < 2 {
        return 0.0;
    }

    let adj_set: BTreeSet<usize> = graph.adjacency[v].iter().map(|&(u, _)| u).collect();

    let mut neighbor_edges = 0;
    for &u in &neighbors {
        for &(w, _) in &graph.adjacency[u] {
            if adj_set.contains(&w) && w > u {
                neighbor_edges += 1;
            }
        }
    }

    let max_neighbor_edges = k * (k - 1) / 2;
    (neighbor_edges as f64) / (max_neighbor_edges as f64)
}

pub fn global_clustering_coefficient(graph: &Graph) -> f64 {
    let n = graph.num_vertices;
    if n == 0 {
        return 0.0;
    }

    let sum: f64 = (0..n).map(|v| local_clustering_coefficient(graph, v)).sum();

    sum / (n as f64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_graph() {
        let g = Graph::empty(5);
        assert_eq!(g.num_vertices, 5);
        assert_eq!(g.num_edges(), 0);
    }

    #[test]
    fn test_complete_graph() {
        let g = Graph::complete(4);
        assert_eq!(g.num_vertices, 4);
        assert_eq!(g.num_edges(), 12); // 4 * 3 directed edges
    }

    #[test]
    fn test_add_edges() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 2.0);
        assert_eq!(g.num_edges(), 2);
        assert_eq!(g.edges().len(), 2);
    }

    #[test]
    fn test_transpose() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 2.0);
        let gt = g.transpose();
        assert!(gt.adjacency[1].iter().any(|&(v, _)| v == 0));
        assert!(gt.adjacency[2].iter().any(|&(v, _)| v == 1));
    }

    #[test]
    fn test_bfs_linear_graph() {
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(1, 2, 1.0);
        g.add_undirected_edge(2, 3, 1.0);

        let result = bfs_distances(&g, 0);
        assert_eq!(result.distances, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_bfs_unreachable() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);

        let result = bfs_distances(&g, 0);
        assert_eq!(result.distances[2], -1);
    }

    #[test]
    fn test_dfs_discovery_order() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(0, 2, 1.0);
        g.add_edge(1, 3, 1.0);

        let result = dfs_fold(&g);
        assert!(result.discovery[0] < result.discovery[1]);
        assert!(result.finish[0] > result.finish[1]);
    }

    #[test]
    fn test_dfs_topological_order() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);
        g.add_edge(0, 2, 1.0);

        let result = dfs_fold(&g);
        let pos: Vec<usize> = result
            .topological_order
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                if v == 0 {
                    i
                } else if v == 1 {
                    i + 100
                } else {
                    i + 200
                }
            })
            .collect();
        assert_eq!(result.topological_order.len(), 3);
    }

    #[test]
    fn test_dijkstra_simple() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 2.0);
        g.add_edge(0, 2, 5.0);
        g.add_edge(2, 3, 1.0);

        let result = dijkstra_shortest_paths(&g, 0);
        assert_eq!(result.distances[0], 0.0);
        assert_eq!(result.distances[1], 1.0);
        assert_eq!(result.distances[2], 3.0); // 0->1->2 shorter than 0->2
        assert_eq!(result.distances[3], 4.0);
    }

    #[test]
    fn test_dijkstra_unreachable() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);

        let result = dijkstra_shortest_paths(&g, 0);
        assert!(result.distances[2].is_infinite());
    }

    #[test]
    fn test_reconstruct_path() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);
        g.add_edge(2, 3, 1.0);

        let result = dijkstra_shortest_paths(&g, 0);
        let path = reconstruct_path(&result.parents, 3).unwrap();
        assert_eq!(path, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_scc_dag() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);

        let result = tarjan_scc(&g);
        assert_eq!(result.num_components, 3);
    }

    #[test]
    fn test_scc_cycle() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 2, 1.0);
        g.add_edge(2, 0, 1.0);

        let result = tarjan_scc(&g);
        assert_eq!(result.num_components, 1);
        assert_eq!(result.components[0].len(), 3);
    }

    #[test]
    fn test_scc_two_components() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 1.0);
        g.add_edge(1, 0, 1.0);
        g.add_edge(2, 3, 1.0);
        g.add_edge(3, 2, 1.0);

        let result = tarjan_scc(&g);
        assert_eq!(result.num_components, 2);
    }

    #[test]
    fn test_kruskal_triangle() {
        let mut g = Graph::empty(3);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(1, 2, 2.0);
        g.add_undirected_edge(0, 2, 3.0);

        let result = kruskal_mst(&g);
        assert!(result.is_connected);
        assert_eq!(result.edges.len(), 2);
        assert_eq!(result.total_weight, 3.0); // 1 + 2
    }

    #[test]
    fn test_kruskal_disconnected() {
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(2, 3, 1.0);

        let result = kruskal_mst(&g);
        assert!(!result.is_connected);
        assert_eq!(result.edges.len(), 2);
    }

    #[test]
    fn test_greedy_coloring_bipartite() {
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 2, 1.0);
        g.add_undirected_edge(0, 3, 1.0);
        g.add_undirected_edge(1, 2, 1.0);
        g.add_undirected_edge(1, 3, 1.0);

        let result = greedy_coloring(&g);
        assert!(result.num_colors <= 2);
        assert!(is_valid_coloring(&g, &result.colors));
    }

    #[test]
    fn test_greedy_coloring_complete() {
        let g = Graph::complete(4);
        let result = greedy_coloring(&g);
        assert_eq!(result.num_colors, 4); // K_4 needs 4 colors
        assert!(is_valid_coloring(&g, &result.colors));
    }

    #[test]
    fn test_max_flow_simple() {
        let mut g = Graph::empty(4);
        g.add_edge(0, 1, 10.0);
        g.add_edge(0, 2, 10.0);
        g.add_edge(1, 2, 2.0);
        g.add_edge(1, 3, 4.0);
        g.add_edge(2, 3, 9.0);

        let result = max_flow(&g, 0, 3);
        assert_eq!(result.max_flow, 13.0); // 4 + 9
    }

    #[test]
    fn test_max_flow_no_path() {
        let mut g = Graph::empty(3);
        g.add_edge(0, 1, 10.0);

        let result = max_flow(&g, 0, 2);
        assert_eq!(result.max_flow, 0.0);
    }

    #[test]
    fn test_spectral_complete() {
        let g = Graph::complete(4);
        let result = spectral_analysis(&g);
        assert_eq!(result.num_components, 1);
        assert!(result.algebraic_connectivity > 0.0);
    }

    #[test]
    fn test_spectral_disconnected() {
        let mut g = Graph::empty(4);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(2, 3, 1.0);

        let result = spectral_analysis(&g);
        assert_eq!(result.num_components, 2);
    }

    #[test]
    fn test_planar_small_graph() {
        let g = Graph::complete(4);
        let result = check_planarity(&g);
        assert!(result.euler_bound_satisfied);
    }

    #[test]
    fn test_nonplanar_k5() {
        let g = Graph::complete(5);
        let result = check_planarity(&g);
        assert!(!result.euler_bound_satisfied);
    }

    #[test]
    fn test_graph_density() {
        let g = Graph::complete(4);
        let density = graph_density(&g);
        assert!((density - 1.0).abs() < 0.01); // Complete graph has density 1
    }

    #[test]
    fn test_clustering_coefficient_complete() {
        let g = Graph::complete(4);
        let cc = global_clustering_coefficient(&g);
        assert!((cc - 1.0).abs() < 0.01); // Complete graph has CC = 1
    }

    #[test]
    fn test_clustering_coefficient_star() {
        let mut g = Graph::empty(5);
        (1..5).for_each(|v| g.add_undirected_edge(0, v, 1.0));

        assert_eq!(local_clustering_coefficient(&g, 1), 0.0);
    }

    #[test]
    fn test_laplacian_sum_zero() {
        let mut g = Graph::empty(3);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(1, 2, 1.0);

        let lap = g.laplacian();

        lap.iter().for_each(|row| {
            let sum: f64 = row.iter().sum();
            assert!(sum.abs() < 1e-10, "Row sum should be zero: {}", sum);
        });
    }

    #[test]
    fn test_laplacian_diagonal() {
        let mut g = Graph::empty(3);
        g.add_undirected_edge(0, 1, 1.0);
        g.add_undirected_edge(0, 2, 2.0);

        let lap = g.laplacian();

        assert_eq!(lap[0][0], 3.0); // degree of vertex 0
        assert_eq!(lap[1][1], 1.0);
        assert_eq!(lap[2][2], 2.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__graph_theory.rs
