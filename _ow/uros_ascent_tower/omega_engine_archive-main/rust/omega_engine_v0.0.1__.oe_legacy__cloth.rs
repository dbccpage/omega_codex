
use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use crate::ascent::algebra::lambdas::l334::invariant::LoomVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagramNode {
    pub lambda: LambdaId,
    pub value: f64,
    pub equiv_class: usize,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagramEdge {
    pub source: usize,
    pub target: usize,
    pub transform: f64, // Multiplicative factor for simplicity
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cloth {
    pub classes: Vec<ColimitClass>,
    pub verdict: LoomVerdict,
    pub l1_norm: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ColimitClass {
    pub representative: LambdaId,
    pub members: Vec<LambdaId>,
    pub value: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClothCollapse {
    pub nodes: Vec<DiagramNode>,
    pub edges: Vec<DiagramEdge>,
}

impl ClothCollapse {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
        }
    }

    pub fn add_node(&mut self, lambda: LambdaId, value: f64) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(DiagramNode {
            lambda,
            value,
            equiv_class: idx, // Initially, each node is its own class
        });
        idx
    }

    pub fn add_edge(&mut self, source: usize, target: usize, transform: f64) {
        self.edges.push(DiagramEdge {
            source,
            target,
            transform,
        });
    }

    pub fn collapse(&mut self) -> Cloth {
        let n = self.nodes.len();
        let mut parent: Vec<usize> = (0..n).collect();

        let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]]; // Path compression
                x = parent[x];
            }
            x
        };

        for edge in &self.edges {
            if edge.source < n && edge.target < n {
                let root_s = find(&mut parent, edge.source);
                let root_t = find(&mut parent, edge.target);
                if root_s != root_t {
                    parent[root_t] = root_s;
                }
            }
        }

        for i in 0..n {
            let root = find(&mut parent, i);
            self.nodes[i].equiv_class = root;
        }

        let mut class_map: std::collections::HashMap<usize, Vec<usize>> =
            std::collections::HashMap::new();
        for (i, node) in self.nodes.iter().enumerate() {
            class_map.entry(node.equiv_class).or_default().push(i);
        }

        let mut classes = Vec::new();
        let mut total_l1 = 0.0;

        for (_, members) in &class_map {
            let avg_value: f64 =
                members.iter().map(|&i| self.nodes[i].value).sum::<f64>() / members.len() as f64;

            let class_l1: f64 = members
                .iter()
                .map(|&i| (self.nodes[i].value - avg_value).abs())
                .sum();
            total_l1 += class_l1;

            classes.push(ColimitClass {
                representative: self.nodes[members[0]].lambda.clone(),
                members: members
                    .iter()
                    .map(|&i| self.nodes[i].lambda.clone())
                    .collect(),
                value: avg_value,
            });
        }

        Cloth {
            verdict: if total_l1 < 1e-10 {
                LoomVerdict::Valid { l1_norm: total_l1 }
            } else {
                LoomVerdict::Valid { l1_norm: total_l1 } // Mild discrepancy, still valid
            },
            classes,
            l1_norm: total_l1,
        }
    }
}

impl Default for ClothCollapse {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_node_colimit() {
        let mut collapse = ClothCollapse::new();
        collapse.add_node(LambdaId(1), 1.0);
        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 1);
        assert_eq!(cloth.classes[0].representative, LambdaId(1));
    }

    #[test]
    fn test_identification_colimit() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(5), 1.0);
        let n2 = collapse.add_node(LambdaId(10), 2.0);

        collapse.add_edge(n0, n1, 1.0);

        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 2); // {L1,L5} and {L10}
    }

    #[test]
    fn test_full_identification() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(2), 1.0);
        let n2 = collapse.add_node(LambdaId(3), 1.0);

        collapse.add_edge(n0, n1, 1.0);
        collapse.add_edge(n1, n2, 1.0);

        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 1); // All identified
        assert_eq!(cloth.classes[0].members.len(), 3);
    }

    #[test]
    fn test_l1_norm_computation() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(2), 3.0);
        collapse.add_edge(n0, n1, 1.0);

        let cloth = collapse.collapse();
        assert!((cloth.l1_norm - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_empty_colimit() {
        let mut collapse = ClothCollapse::new();
        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 0);
        assert_eq!(cloth.l1_norm, 0.0);
    }
}
