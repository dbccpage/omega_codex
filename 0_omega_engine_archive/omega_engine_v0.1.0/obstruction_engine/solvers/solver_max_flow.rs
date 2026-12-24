//! Max Flow Solver using Dinic's Algorithm
//! Optimized for DAGs and poset graphs.
//! Time complexity: O(V²E) general, O(E√V) for unit-capacity DAGs.

use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use std::collections::{HashSet, VecDeque};

pub struct MaxFlowSolver;

#[derive(Debug, Clone)]
pub struct MinCutResult {
    pub max_flow: f64,
    pub source_partition: HashSet<usize>,
    pub sink_partition: HashSet<usize>,
}

impl MaxFlowSolver {
    pub fn new() -> Self {
        Self
    }

    pub fn solve_min_cut(
        &self,
        graph: &FinitePosetGraph,
        source: usize,
        sink: usize,
    ) -> Result<MinCutResult, String> {
        let n = graph.num_nodes();
        if source >= n || sink >= n {
            return Err("Invalid source or sink node".to_string());
        }
        if source == sink {
            return Err("Source and sink must be distinct".to_string());
        }

        let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; n];
        let mut capacity = vec![];

        let mut add_edge = |from: usize, to: usize, cap: f64| {
            let idx1 = capacity.len();
            let idx2 = capacity.len() + 1;
            capacity.push(cap);
            capacity.push(0.0);

            adj[from].push((to, idx1));
            adj[to].push((from, idx2));
        };

        for &(u, v) in graph.edges() {
            if u < n && v < n {
                add_edge(u, v, 1.0);
            }
        }

        let mut residual = capacity.clone();
        let mut level = vec![0; n];
        let mut ptr = vec![0; n];

        let mut bfs = |source: usize,
                       sink: usize,
                       level: &mut [i32],
                       residual: &[f64],
                       adj: &[Vec<(usize, usize)>]|
         -> bool {
            level.fill(-1_i32 as i32);
            let mut queue = VecDeque::new();
            queue.push_back(source);
            level[source] = 0;

            while let Some(u) = queue.pop_front() {
                for &(v, edge_idx) in &adj[u] {
                    if level[v] < 0 && residual[edge_idx] > 1e-10 {
                        level[v] = level[u] + 1;
                        queue.push_back(v);
                    }
                }
            }
            level[sink] >= 0
        };

        let mut dfs_blocking = |start: usize,
                                sink: usize,
                                mut flow_limit: f64,
                                residual: &mut [f64],
                                level: &[i32],
                                ptr: &mut [usize],
                                adj: &[Vec<(usize, usize)>]|
         -> f64 {
            let mut total_flow = 0.0;
            let mut stack = Vec::new();
            let mut path = Vec::new();

            while total_flow < flow_limit {
                stack.clear();
                path.clear();
                ptr.fill(0);

                stack.push((start, flow_limit - total_flow));
                let mut found = false;

                while let Some((u, in_flow)) = stack.pop() {
                    if u == sink {
                        let delta = in_flow.min(flow_limit - total_flow);
                        total_flow += delta;
                        for &(edge_idx, dir) in &path {
                            let fdir = dir as f64;
                            residual[edge_idx] -= delta * fdir;
                            residual[edge_idx ^ 1] += delta * fdir;
                        }
                        found = true;
                        break;
                    }

                    let mut pushed = false;
                    for i in ptr[u]..adj[u].len() {
                        let (v, edge_idx) = adj[u][i];
                        if level[v] == level[u] + 1 && residual[edge_idx] > 1e-10 {
                            let flow = in_flow.min(residual[edge_idx]);
                            stack.push((u, in_flow));
                            stack.push((v, flow));
                            path.push((edge_idx, 1));
                            ptr[u] = i + 1;
                            pushed = true;
                            break;
                        }
                    }
                    if !pushed {
                        if !path.is_empty() {
                            path.pop();
                        }
                    }
                }
                if !found {
                    break;
                }
            }
            total_flow
        };

        let mut max_flow = 0.0;

        while bfs(source, sink, &mut level, &residual, &adj) {
            ptr.fill(0);
            loop {
                let pushed = dfs_blocking(
                    source,
                    sink,
                    f64::INFINITY,
                    &mut residual,
                    &level,
                    &mut ptr,
                    &adj,
                );
                if pushed <= 1e-10 {
                    break;
                }
                max_flow += pushed;
            }
        }

        let mut source_partition = HashSet::new();
        let mut visited = vec![false; n];
        let mut queue = VecDeque::new();
        queue.push_back(source);
        visited[source] = true;

        while let Some(u) = queue.pop_front() {
            source_partition.insert(u);
            for &(v, edge_idx) in &adj[u] {
                if !visited[v] && residual[edge_idx] > 1e-10 {
                    visited[v] = true;
                    queue.push_back(v);
                }
            }
        }

        let mut sink_partition = HashSet::new();
        for i in 0..n {
            if !source_partition.contains(&i) {
                sink_partition.insert(i);
            }
        }

        Ok(MinCutResult {
            max_flow,
            source_partition,
            sink_partition,
        })
    }

    #[allow(dead_code)]
    fn dfs_with_residual(
        &self,
        u: usize,
        sink: usize,
        flow: f64,
        adj: &Vec<Vec<(usize, usize)>>,
        residual: &mut Vec<f64>,
        level: &Vec<i32>,
        ptr: &mut Vec<usize>,
    ) -> f64 {
        if u == sink {
            return flow;
        }
        for i in ptr[u]..adj[u].len() {
            let (v, edge_idx) = adj[u][i];
            if level[v] == level[u] + 1 && residual[edge_idx] > 1e-10 {
                let pushed = (flow).min(residual[edge_idx]);
                let delta = self.dfs_with_residual(v, sink, pushed, adj, residual, level, ptr);
                if delta > 1e-10 {
                    residual[edge_idx] -= delta;
                    residual[edge_idx ^ 1] += delta;
                    return delta;
                }
            }
            ptr[u] += 1;
        }
        0.0
    }
}

impl Default for MaxFlowSolver {
    fn default() -> Self {
        Self::new()
    }
}
