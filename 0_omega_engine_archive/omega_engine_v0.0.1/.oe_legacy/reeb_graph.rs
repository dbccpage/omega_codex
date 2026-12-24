
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReebNode {
    pub id: usize,
    pub function_value: f64,
    pub event: CriticalEvent,
    pub component_size: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CriticalEvent {
    Birth,
    Merge,
    Split,
    Death,
    Regular,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReebArc {
    pub source: usize,
    pub target: usize,
    pub lower: f64,
    pub upper: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReebGraph {
    pub nodes: Vec<ReebNode>,
    pub arcs: Vec<ReebArc>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReebInput {
    pub vertices: Vec<(usize, f64)>,
    pub edges: Vec<(usize, usize)>,
}

pub fn compute_reeb_graph(input: &ReebInput) -> ReebGraph {
    if input.vertices.is_empty() {
        return ReebGraph {
            nodes: vec![],
            arcs: vec![],
        };
    }

    let mut sorted_verts: Vec<(usize, f64)> = input.vertices.clone();
    sorted_verts.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal));

    let mut adj: HashMap<usize, Vec<usize>> = HashMap::new();
    for &(u, v) in &input.edges {
        adj.entry(u).or_default().push(v);
        adj.entry(v).or_default().push(u);
    }

    let max_id = input.vertices.iter().map(|v| v.0).max().unwrap_or(0);
    let mut parent: Vec<usize> = (0..=max_id).collect();
    let mut rank: Vec<usize> = vec![0; max_id + 1];

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    fn union(parent: &mut [usize], rank: &mut [usize], x: usize, y: usize) -> bool {
        let rx = find(parent, x);
        let ry = find(parent, y);
        if rx == ry {
            return false;
        }
        if rank[rx] < rank[ry] {
            parent[rx] = ry;
        } else if rank[rx] > rank[ry] {
            parent[ry] = rx;
        } else {
            parent[ry] = rx;
            rank[rx] += 1;
        }
        true
    }

    let mut nodes: Vec<ReebNode> = Vec::new();
    let mut arcs: Vec<ReebArc> = Vec::new();
    let mut processed: Vec<bool> = vec![false; max_id + 1];
    let mut node_id = 0;

    let mut active_arcs: HashMap<usize, (usize, f64)> = HashMap::new();

    for &(v, fval) in &sorted_verts {
        let neighbors: Vec<usize> = adj
            .get(&v)
            .map(|ns| ns.iter().copied().filter(|&n| processed[n]).collect())
            .unwrap_or_default();

        if neighbors.is_empty() {
            nodes.push(ReebNode {
                id: node_id,
                function_value: fval,
                event: CriticalEvent::Birth,
                component_size: 1,
            });
            active_arcs.insert(v, (node_id, fval));
            node_id += 1;
        } else {
            let mut neighbor_roots: Vec<usize> =
                neighbors.iter().map(|&n| find(&mut parent, n)).collect();
            neighbor_roots.sort_unstable();
            neighbor_roots.dedup();

            if neighbor_roots.len() == 1 {
                union(&mut parent, &mut rank, v, neighbor_roots[0]);
            } else {
                nodes.push(ReebNode {
                    id: node_id,
                    function_value: fval,
                    event: CriticalEvent::Merge,
                    component_size: neighbor_roots.len(),
                });

                for &root in &neighbor_roots {
                    if let Some((src_node, src_fval)) = active_arcs.remove(&root) {
                        arcs.push(ReebArc {
                            source: src_node,
                            target: node_id,
                            lower: src_fval,
                            upper: fval,
                        });
                    }
                    union(&mut parent, &mut rank, v, root);
                }

                let new_root = find(&mut parent, v);
                active_arcs.insert(new_root, (node_id, fval));
                node_id += 1;
            }
        }

        processed[v] = true;
    }

    let max_fval = sorted_verts.last().map(|v| v.1).unwrap_or(0.0);
    for (_, (src_node, src_fval)) in active_arcs {
        nodes.push(ReebNode {
            id: node_id,
            function_value: max_fval,
            event: CriticalEvent::Death,
            component_size: 0,
        });
        arcs.push(ReebArc {
            source: src_node,
            target: node_id,
            lower: src_fval,
            upper: max_fval,
        });
        node_id += 1;
    }

    ReebGraph { nodes, arcs }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_reeb_line() {
        let input = ReebInput {
            vertices: vec![(0, 0.0), (1, 1.0), (2, 2.0)],
            edges: vec![(0, 1), (1, 2)],
        };
        let rg = compute_reeb_graph(&input);
        assert!(!rg.nodes.is_empty());
        assert!(!rg.arcs.is_empty());
    }

    #[test]
    fn test_reeb_merge() {
        let input = ReebInput {
            vertices: vec![(0, 0.0), (1, 0.0), (2, 1.0), (3, 2.0)],
            edges: vec![(0, 2), (1, 2), (2, 3)],
        };
        let rg = compute_reeb_graph(&input);
        let merges: Vec<_> = rg
            .nodes
            .iter()
            .filter(|n| n.event == CriticalEvent::Merge)
            .collect();
        assert_eq!(merges.len(), 1);
        assert!((merges[0].function_value - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_reeb_empty() {
        let input = ReebInput {
            vertices: vec![],
            edges: vec![],
        };
        let rg = compute_reeb_graph(&input);
        assert!(rg.nodes.is_empty());
        assert!(rg.arcs.is_empty());
    }

    #[test]
    fn test_reeb_single_point() {
        let input = ReebInput {
            vertices: vec![(0, 5.0)],
            edges: vec![],
        };
        let rg = compute_reeb_graph(&input);
        assert!(!rg.nodes.is_empty());
        assert_eq!(rg.nodes[0].event, CriticalEvent::Birth);
    }
}
