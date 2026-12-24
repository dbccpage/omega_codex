use crate::obstruction_engine::solvers::solver_max_flow::MaxFlowSolver;
use crate::obstruction_engine::solvers::solver_max_flow::MinCutResult;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct GomoryHuTree {
    n: usize,
    tree: Vec<Vec<(usize, f64)>>,
}

impl GomoryHuTree {
    pub fn build(graph: &FinitePosetGraph, flow_solver: &MaxFlowSolver) -> Result<Self, String> {
        let n = graph.num_nodes();
        if n == 0 {
            return Err("Empty graph".to_string());
        }

        let mut cap = vec![vec![0.0; n]; n];
        for &(u, v) in graph.edges() {
            if u < n && v < n {
                cap[u][v] += 1.0;
                cap[v][u] += 1.0;
            }
        }

        let mut tree: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n];

        let mut component: Vec<usize> = (0..n).collect();
        let mut super_nodes: Vec<BTreeSet<usize>> = (0..n).map(|i| [i].into()).collect();

        let mut g: Vec<Vec<f64>> = cap.clone();

        for _ in 1..n {
            let mut k1 = 0;
            while super_nodes[k1].is_empty() {
                k1 += 1;
            }
            let mut k2 = k1 + 1;
            while k2 < n && super_nodes[k2].is_empty() {
                k2 += 1;
            }
            if k2 >= n {
                break;
            }

            let s = *super_nodes[k1].iter().next().unwrap();
            let t = *super_nodes[k2].iter().next().unwrap();

            match flow_solver.solve_min_cut(graph, s, t) {
                Ok(result) => {
                    let cut_weight = result.max_flow;

                    let comp_s = component[s];
                    let comp_t = component[t];

                    tree[comp_s].push((comp_t, cut_weight));
                    tree[comp_t].push((comp_s, cut_weight));

                    let k2_nodes = super_nodes[k2].clone();
                    super_nodes[k1].extend(k2_nodes);
                    super_nodes[k2].clear();

                    for &node in &super_nodes[k1] {
                        component[node] = comp_s;
                    }

                    for j in 0..n {
                        if j != k1 && !super_nodes[j].is_empty() {
                            g[k1][j] += g[k2][j];
                            g[j][k1] += g[j][k2];
                        }
                    }
                    for j in 0..n {
                        g[k2][j] = 0.0;
                        g[j][k2] = 0.0;
                    }
                }
                Err(e) => {
                    return Err(format!("Max-flow failed for {}–{}: {}", s, t, e));
                }
            }
        }

        Ok(GomoryHuTree { n, tree })
    }

    pub fn min_cut(&self, s: usize, t: usize) -> Result<f64, String> {
        if s >= self.n || t >= self.n {
            return Err("Node index out of bounds".to_string());
        }
        if s == t {
            return Ok(0.0);
        }

        let mut visited = vec![false; self.n];
        let mut parent = vec![None; self.n];
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(s);
        visited[s] = true;

        while let Some(u) = queue.pop_front() {
            for &(v, w) in &self.tree[u] {
                if !visited[v] {
                    visited[v] = true;
                    parent[v] = Some((u, w));
                    queue.push_back(v);
                    if v == t {
                        break;
                    }
                }
            }
        }

        if !visited[t] {
            return Err("No path in Gomory-Hu tree".to_string());
        }

        let mut min_cut = f64::INFINITY;
        let mut cur = t;
        while let Some((prev, weight)) = parent[cur] {
            min_cut = min_cut.min(weight);
            cur = prev;
        }

        Ok(min_cut)
    }

    pub fn min_cut_partition(
        &self,
        graph: &FinitePosetGraph,
        s: usize,
        t: usize,
        flow_solver: &MaxFlowSolver,
    ) -> Result<MinCutResult, String> {
        flow_solver.solve_min_cut(graph, s, t)
    }

    pub fn sample_random_cut(&self) -> Option<(HashSet<usize>, HashSet<usize>, f64)> {
        let edges: Vec<_> = self
            .tree
            .iter()
            .enumerate()
            .flat_map(|(u, neighbors)| {
                neighbors
                    .iter()
                    .filter(move |&&(v, _)| u < v)
                    .map(move |&(v, w)| (u, v, w))
            })
            .collect();

        if edges.is_empty() {
            return None;
        }

        let idx: usize = (rand::random::<f64>() * edges.len() as f64) as usize;
        let (u, v, weight) = edges[idx];

        let mut s_set = HashSet::new();
        self.dfs_collect(u, v, &mut s_set);

        let t_set = (0..self.n).filter(|&x| !s_set.contains(&x)).collect();

        Some((s_set, t_set, weight))
    }

    fn dfs_collect(&self, u: usize, blocked: usize, visited: &mut HashSet<usize>) {
        if visited.contains(&u) {
            return;
        }
        visited.insert(u);
        for &(v, _) in &self.tree[u] {
            if v != blocked {
                self.dfs_collect(v, u, visited);
            }
        }
    }

    pub fn edges(&self) -> Vec<(usize, usize, f64)> {
        let mut edges = Vec::new();
        for u in 0..self.n {
            for &(v, w) in &self.tree[u] {
                if u < v {
                    edges.push((u, v, w));
                }
            }
        }
        edges
    }
}

// -----------------------------
// INCREMENTAL GOMORY-HU TREE
// -----------------------------

#[derive(Debug, Clone)]
pub struct IncrementalGomoryHu {
    base_tree: GomoryHuTree,
    graph: FinitePosetGraph,
    last_cap: Vec<Vec<f64>>,
}

impl IncrementalGomoryHu {
    pub fn new(graph: FinitePosetGraph, flow_solver: &MaxFlowSolver) -> Result<Self, String> {
        let n = graph.num_nodes();
        let mut cap = vec![vec![0.0; n]; n];
        for &(u, v) in graph.edges() {
            cap[u][v] += 1.0;
            cap[v][u] += 1.0;
        }

        let base_tree = GomoryHuTree::build(&graph, flow_solver)?;
        Ok(IncrementalGomoryHu {
            base_tree,
            graph,
            last_cap: cap,
        })
    }

    pub fn update_graph(
        &mut self,
        new_graph: FinitePosetGraph,
        flow_solver: &MaxFlowSolver,
    ) -> Result<(), String> {
        let n = self.graph.num_nodes();
        if new_graph.num_nodes() != n {
            *self = IncrementalGomoryHu::new(new_graph, flow_solver)?;
            return Ok(());
        }

        let mut new_cap = vec![vec![0.0; n]; n];
        for &(u, v) in new_graph.edges() {
            new_cap[u][v] += 1.0;
            new_cap[v][u] += 1.0;
        }

        let mut changed = false;
        for i in 0..n {
            for j in 0..n {
                if (new_cap[i][j] - self.last_cap[i][j]).abs() > 1e-6 {
                    changed = true;
                    break;
                }
            }
            if changed {
                break;
            }
        }

        if changed {
            self.graph = new_graph;
            self.last_cap = new_cap;
            self.base_tree = GomoryHuTree::build(&self.graph, flow_solver)?;
        }

        Ok(())
    }

    pub fn tree(&self) -> &GomoryHuTree {
        &self.base_tree
    }
}

// -----------------------------
// WEIGHTED SAMPLING
// -----------------------------

use rand::prelude::*;

#[derive(Debug, Clone, Copy)]
pub enum CutWeighting {
    Uniform,
    ByCutValue,
    InverseCutValue,
    Balanced(f64),
    Custom(fn(usize, usize, f64, &HashSet<usize>) -> f64),
}

impl GomoryHuTree {
    pub fn sample_weighted_cut<F>(
        &self,
        weight_fn: F,
    ) -> Option<(HashSet<usize>, HashSet<usize>, f64)>
    where
        F: Fn(usize, usize, f64, &HashSet<usize>) -> f64,
    {
        let edges = self.edges();
        let mut scores = Vec::with_capacity(edges.len());
        let mut total = 0.0;

        for (u, v, w) in &edges {
            let mut s_set = HashSet::new();
            self.dfs_collect(*u, *v, &mut s_set);
            let score = weight_fn(*u, *v, *w, &s_set);
            if score > 0.0 {
                scores.push(score);
                total += score;
            } else {
                scores.push(0.0);
            }
        }

        if total == 0.0 {
            return None;
        }

        let mut target = rand::random::<f64>() * total;
        for (i, (u, v, w)) in edges.iter().enumerate() {
            target -= scores[i];
            if target <= 0.0 {
                let mut s_set = HashSet::new();
                self.dfs_collect(*u, *v, &mut s_set);
                let t_set = (0..self.n).filter(|x| !s_set.contains(x)).collect();
                return Some((s_set, t_set, *w));
            }
        }

        None
    }

    pub fn sample_cut_with_strategy(
        &self,
        strategy: CutWeighting,
    ) -> Option<(HashSet<usize>, HashSet<usize>, f64)> {
        match strategy {
            CutWeighting::Uniform => self.sample_random_cut(),
            CutWeighting::ByCutValue => {
                self.sample_weighted_cut(|_, _, cut_val, _| cut_val.max(1e-6))
            }
            CutWeighting::InverseCutValue => {
                self.sample_weighted_cut(|_, _, cut_val, _| 1.0 / (cut_val + 1e-6))
            }
            CutWeighting::Balanced(bias) => {
                let n = self.n as f64;
                self.sample_weighted_cut(move |_, _, _, s| {
                    let size = s.len() as f64;
                    let imbalance = (size - n / 2.0).abs();
                    let balance_score = (-imbalance / bias).exp();
                    balance_score.max(1e-6)
                })
            }
            CutWeighting::Custom(f) => self.sample_weighted_cut(f),
        }
    }
}

// -----------------------------
// HIERARCHICAL CLUSTERING
// -----------------------------

use std::cmp::Reverse;

struct UnionFind {
    parent: Vec<usize>,
    rank: Vec<usize>,
}
impl UnionFind {
    fn new(n: usize) -> Self {
        UnionFind {
            parent: (0..n).collect(),
            rank: vec![0; n],
        }
    }
    fn find(&mut self, i: usize) -> usize {
        if self.parent[i] != i {
            self.parent[i] = self.find(self.parent[i]);
        }
        self.parent[i]
    }
    fn union(&mut self, i: usize, j: usize) {
        let root_i = self.find(i);
        let root_j = self.find(j);
        if root_i != root_j {
            if self.rank[root_i] < self.rank[root_j] {
                self.parent[root_i] = root_j;
            } else if self.rank[root_i] > self.rank[root_j] {
                self.parent[root_j] = root_i;
            } else {
                self.parent[root_j] = root_i;
                self.rank[root_i] += 1;
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct ClusterTree {
    pub merges: Vec<(usize, usize, f64)>,
    pub final_clusters: Vec<HashSet<usize>>,
}

impl GomoryHuTree {
    pub fn hierarchical_clustering(&self) -> ClusterTree {
        let n = self.n;
        let mut edges: Vec<(f64, usize, usize)> = self
            .edges()
            .into_iter()
            .map(|(u, v, w)| (w, u, v))
            .collect();

        edges.sort_by_key(|e| Reverse(e.0 as u64));

        let mut uf = UnionFind::new(n);
        let mut components: Vec<HashSet<usize>> = (0..n).map(|i| [i].into()).collect();
        let mut merges = Vec::new();

        for (w, u, v) in edges {
            let u_root = uf.find(u);
            let v_root = uf.find(v);
            if u_root != v_root {
                let drained: Vec<_> = components[v_root].drain().collect();
                components[u_root].extend(drained);
                uf.union(u_root, v_root);
                merges.push((u, v, w));
            }
        }

        let final_clusters: Vec<_> = components.into_iter().filter(|c| !c.is_empty()).collect();

        ClusterTree {
            merges,
            final_clusters,
        }
    }

    pub fn k_way_partition(&self, k: usize) -> Vec<HashSet<usize>> {
        if k >= self.n {
            return self.unit_clusters();
        }
        if k == 1 {
            return vec![(0..self.n).collect()];
        }

        let mut edges: Vec<(f64, usize, usize)> = self
            .edges()
            .into_iter()
            .map(|(u, v, w)| (w, u, v))
            .collect();

        edges.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        let threshold = edges[k - 2].0;

        let mut visited = vec![false; self.n];
        let mut clusters = Vec::new();

        for i in 0..self.n {
            if !visited[i] {
                let mut cluster = HashSet::new();
                self.dfs_with_max_cut(i, threshold, &mut visited, &mut cluster);
                clusters.push(cluster);
            }
        }

        clusters
    }

    fn dfs_with_max_cut(
        &self,
        u: usize,
        max_cut: f64,
        visited: &mut Vec<bool>,
        cluster: &mut HashSet<usize>,
    ) {
        if visited[u] {
            return;
        }
        visited[u] = true;
        cluster.insert(u);
        for &(v, w) in &self.tree[u] {
            if w >= max_cut && !visited[v] {
                self.dfs_with_max_cut(v, max_cut, visited, cluster);
            }
        }
    }

    fn unit_clusters(&self) -> Vec<HashSet<usize>> {
        (0..self.n).map(|i| [i].into()).collect()
    }
}

// -----------------------------
// DIRECTED EXTENSION
// -----------------------------

pub struct DirectedCutSampler {
    pub gh_undir: GomoryHuTree,
    pub gh_rev: Option<GomoryHuTree>,
}

impl DirectedCutSampler {
    pub fn build(graph: &FinitePosetGraph, flow_solver: &MaxFlowSolver) -> Result<Self, String> {
        let gh_undir = GomoryHuTree::build(graph, flow_solver)?;
        Ok(DirectedCutSampler {
            gh_undir,
            gh_rev: None,
        })
    }

    pub fn sample_directed_cut(
        &self,
        graph: &FinitePosetGraph,
        _flow_solver: &MaxFlowSolver,
    ) -> Option<(HashSet<usize>, HashSet<usize>, f64)> {
        let (s, t, weight) = self
            .gh_undir
            .sample_cut_with_strategy(CutWeighting::Balanced(15.0))?;

        let mut forward: f64 = 0.0;
        let mut backward: f64 = 0.0;
        for &(u, v) in graph.edges() {
            if s.contains(&u) && t.contains(&v) {
                forward += 1.0;
            } else if t.contains(&u) && s.contains(&v) {
                backward += 1.0;
            }
        }

        let directionality = (forward - backward).abs();
        if directionality < 0.5 {
            return None;
        }

        if forward > backward {
            Some((s, t, weight))
        } else {
            Some((t, s, weight))
        }
    }
}

// -----------------------------
// MCMC PROPOSAL ENGINE
// -----------------------------

pub struct CutProposalEngine {
    incremental_gh: IncrementalGomoryHu,
}

impl CutProposalEngine {
    pub fn new(graph: FinitePosetGraph, flow_solver: &MaxFlowSolver) -> Result<Self, String> {
        let incremental_gh = IncrementalGomoryHu::new(graph, flow_solver)?;
        Ok(Self { incremental_gh })
    }

    pub fn propose(
        &mut self,
        graph: &FinitePosetGraph,
        flow_solver: &MaxFlowSolver,
    ) -> Option<(HashSet<usize>, HashSet<usize>)> {
        self.incremental_gh
            .update_graph(graph.clone(), flow_solver)
            .ok()?;

        let tree = self.incremental_gh.tree();

        let strategy = if graph.num_nodes() > 50 {
            CutWeighting::Balanced(20.0)
        } else {
            CutWeighting::ByCutValue
        };

        let (s, t, _) = tree.sample_cut_with_strategy(strategy)?;
        Some((s, t))
    }

    pub fn hierarchical_partition(&self, k: usize) -> Vec<HashSet<usize>> {
        self.incremental_gh.tree().k_way_partition(k)
    }
}
