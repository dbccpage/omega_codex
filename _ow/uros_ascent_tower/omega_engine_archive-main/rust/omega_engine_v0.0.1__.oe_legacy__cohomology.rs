
use std::collections::HashSet;

#[derive(Debug, Clone, Default)]
pub struct CechCohomology {
    pub betti: Vec<usize>,
    pub euler_char: i64,
    pub betti_1: usize,
    pub exact: bool,
}

impl CechCohomology {
    pub fn new(betti: Vec<usize>) -> Self {
        let euler_char = betti
            .iter()
            .enumerate()
            .map(|(k, &b)| if k % 2 == 0 { b as i64 } else { -(b as i64) })
            .sum();
        let betti_1 = betti.get(1).copied().unwrap_or(0);
        let exact = betti_1 == 0;
        Self {
            betti,
            euler_char,
            betti_1,
            exact,
        }
    }

    pub fn from_simplices(_simplices: &[Vec<usize>]) -> Self {
        Self::new(vec![1])
    }

    pub fn compute(num_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let homology = GraphHomology::from_edges(num_vertices, edges);
        Self::new(vec![homology.components, homology.cycles])
    }
}

#[derive(Debug, Clone, Default)]
pub struct GraphHomology {
    pub vertices: usize,
    pub edges: usize,
    pub components: usize,
    pub cycles: usize,
}

impl GraphHomology {
    pub fn new(vertices: usize, edges: usize, components: usize) -> Self {
        let cycles = edges.saturating_sub(vertices).saturating_add(components);
        Self {
            vertices,
            edges,
            components,
            cycles,
        }
    }

    pub fn from_edges(num_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let mut parent: Vec<usize> = (0..num_vertices).collect();

        fn find(parent: &mut [usize], x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        for &(u, v) in edges {
            let pu = find(&mut parent, u);
            let pv = find(&mut parent, v);
            if pu != pv {
                parent[pu] = pv;
            }
        }

        let components: HashSet<usize> = (0..num_vertices).map(|i| find(&mut parent, i)).collect();

        Self::new(num_vertices, edges.len(), components.len())
    }
}

#[derive(Debug, Clone, Default)]
pub struct DirectedCycleAnalysis {
    pub has_cycles: bool,
    pub scc_count: usize,
    pub cyclic_nodes: Vec<usize>,
}

impl DirectedCycleAnalysis {
    pub fn new(has_cycles: bool, scc_count: usize, cyclic_nodes: Vec<usize>) -> Self {
        Self {
            has_cycles,
            scc_count,
            cyclic_nodes,
        }
    }

    pub fn analyze(_num_vertices: usize, _edges: &[(usize, usize)]) -> Self {
        Self::new(false, 0, vec![])
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReasoningTopology {
    Linear,
    Tree,
    Dag,
    Cyclic,
    Disconnected,
}

impl ReasoningTopology {
    pub fn classify(homology: &GraphHomology, cycle_analysis: &DirectedCycleAnalysis) -> Self {
        if homology.components > 1 {
            ReasoningTopology::Disconnected
        } else if cycle_analysis.has_cycles {
            ReasoningTopology::Cyclic
        } else if homology.cycles > 0 {
            ReasoningTopology::Dag
        } else if homology.edges + 1 == homology.vertices {
            ReasoningTopology::Tree
        } else {
            ReasoningTopology::Linear
        }
    }
}

impl Default for ReasoningTopology {
    fn default() -> Self {
        ReasoningTopology::Linear
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_homology_tree() {
        let h = GraphHomology::from_edges(4, &[(0, 1), (1, 2), (1, 3)]);
        assert_eq!(h.components, 1);
        assert_eq!(h.cycles, 0);
    }

    #[test]
    fn test_graph_homology_cycle() {
        let h = GraphHomology::from_edges(3, &[(0, 1), (1, 2), (2, 0)]);
        assert_eq!(h.components, 1);
        assert_eq!(h.cycles, 1);
    }

    #[test]
    fn test_cech_euler_char() {
        let c = CechCohomology::new(vec![1]);
        assert_eq!(c.euler_char, 1);

        let c = CechCohomology::new(vec![1, 1]);
        assert_eq!(c.euler_char, 0);
    }
}
