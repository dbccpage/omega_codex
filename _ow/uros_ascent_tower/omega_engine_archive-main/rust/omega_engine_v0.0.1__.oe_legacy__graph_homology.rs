

#[derive(Clone, Debug)]
pub struct GraphHomology {
    pub betti_0: usize,
    pub betti_1: usize,
    pub euler_characteristic: isize,
    pub exact: bool,
}

impl GraphHomology {
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        if nodes == 0 {
            return Self {
                betti_0: 0,
                betti_1: 0,
                euler_characteristic: 0,
                exact: true,
            };
        }

        let mut adj = vec![vec![]; nodes];
        for &(u, v) in edges {
            if u < nodes && v < nodes {
                adj[u].push(v);
                adj[v].push(u);
            }
        }

        let mut visited = vec![false; nodes];
        let mut components = 0;
        for i in 0..nodes {
            if !visited[i] {
                components += 1;
                let mut stack = vec![i];
                while let Some(curr) = stack.pop() {
                    if !visited[curr] {
                        visited[curr] = true;
                        for &neighbor in &adj[curr] {
                            if !visited[neighbor] {
                                stack.push(neighbor);
                            }
                        }
                    }
                }
            }
        }

        let b0 = components;
        let v = nodes as isize;
        let e = edges.len() as isize;
        let chi = v - e;

        let b1 = (b0 as isize - chi).max(0) as usize;

        let exact = (b0 == 1) && (b1 == 0);

        Self {
            betti_0: b0,
            betti_1: b1,
            euler_characteristic: chi,
            exact,
        }
    }
}

pub type CechCohomology = GraphHomology;

#[derive(Clone, Debug)]
pub struct DirectedCycleAnalysis {
    pub scc_count: usize,
    pub cyclic_scc_sizes: Vec<usize>,
    pub n_cyclic: usize,
    pub is_dag: bool,
    pub max_scc_size: usize,
}

impl DirectedCycleAnalysis {
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        if nodes == 0 {
            return Self {
                scc_count: 0,
                cyclic_scc_sizes: vec![],
                n_cyclic: 0,
                is_dag: true,
                max_scc_size: 0,
            };
        }

        let mut adj = vec![vec![]; nodes];
        for &(u, v) in edges {
            if u < nodes && v < nodes {
                adj[u].push(v);
            }
        }

        let mut index_counter: usize = 0;
        let mut stack: Vec<usize> = Vec::new();
        let mut on_stack = vec![false; nodes];
        let mut indices = vec![usize::MAX; nodes]; // usize::MAX = undefined
        let mut lowlinks = vec![0usize; nodes];
        let mut sccs: Vec<Vec<usize>> = Vec::new();

        for start in 0..nodes {
            if indices[start] != usize::MAX {
                continue;
            }

            let mut dfs: Vec<(usize, usize)> = vec![(start, 0)];
            indices[start] = index_counter;
            lowlinks[start] = index_counter;
            index_counter += 1;
            stack.push(start);
            on_stack[start] = true;

            while let Some((v, ni)) = dfs.last_mut() {
                let v = *v;
                if *ni < adj[v].len() {
                    let w = adj[v][*ni];
                    *ni += 1;

                    if indices[w] == usize::MAX {
                        indices[w] = index_counter;
                        lowlinks[w] = index_counter;
                        index_counter += 1;
                        stack.push(w);
                        on_stack[w] = true;
                        dfs.push((w, 0));
                    } else if on_stack[w] {
                        lowlinks[v] = lowlinks[v].min(indices[w]);
                    }
                } else {
                    if lowlinks[v] == indices[v] {
                        let mut scc = Vec::new();
                        loop {
                            let w = stack.pop().unwrap();
                            on_stack[w] = false;
                            scc.push(w);
                            if w == v {
                                break;
                            }
                        }
                        sccs.push(scc);
                    }

                    let lv = lowlinks[v];
                    dfs.pop();
                    if let Some((parent, _)) = dfs.last() {
                        lowlinks[*parent] = lowlinks[*parent].min(lv);
                    }
                }
            }
        }

        let scc_count = sccs.len();
        let cyclic: Vec<usize> = sccs
            .iter()
            .filter(|scc| scc.len() > 1)
            .map(|scc| scc.len())
            .collect();
        let max_scc = sccs.iter().map(|s| s.len()).max().unwrap_or(0);

        DirectedCycleAnalysis {
            scc_count,
            n_cyclic: cyclic.len(),
            cyclic_scc_sizes: cyclic,
            is_dag: max_scc <= 1,
            max_scc_size: max_scc,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ReasoningTopology {
    pub homology: GraphHomology,
    pub directed: DirectedCycleAnalysis,
}

impl ReasoningTopology {
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        ReasoningTopology {
            homology: GraphHomology::compute(nodes, edges),
            directed: DirectedCycleAnalysis::compute(nodes, edges),
        }
    }

    pub fn is_sound(&self) -> bool {
        self.homology.exact && self.directed.is_dag
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_homology() {
        let tree_edges = vec![(0, 1), (1, 2)];
        let h_tree = GraphHomology::compute(3, &tree_edges);
        assert_eq!(h_tree.betti_0, 1);
        assert_eq!(h_tree.betti_1, 0);

        let cycle_edges = vec![(0, 1), (1, 2), (2, 0)];
        let h_cycle = GraphHomology::compute(3, &cycle_edges);
        assert_eq!(h_cycle.betti_0, 1);
        assert_eq!(h_cycle.betti_1, 1);
    }
}
