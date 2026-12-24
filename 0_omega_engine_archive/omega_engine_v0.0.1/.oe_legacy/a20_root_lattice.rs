
use serde::{Deserialize, Serialize};

pub const A20_DIMENSION: usize = 21;
pub const TOTAL_ROOT_LAMBDAS: usize = 420;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct RootVector {
    pub i: usize,
    pub j: usize,
}

impl RootVector {
    pub fn apply_differential(&self, state: &[f64; A20_DIMENSION]) -> f64 {
        state[self.i] - state[self.j]
    }
}

pub struct A20RootLattice {
    pub roots: Vec<RootVector>,
    pub fundamental_cycles: Vec<Vec<usize>>,
}

impl A20RootLattice {
    pub fn build() -> Self {
        let mut roots = Vec::with_capacity(TOTAL_ROOT_LAMBDAS);

        for i in 0..A20_DIMENSION {
            for j in 0..A20_DIMENSION {
                if i != j {
                    roots.push(RootVector { i, j });
                }
            }
        }

        assert_eq!(
            roots.len(),
            TOTAL_ROOT_LAMBDAS,
            "A_20 must contain exactly 420 roots."
        );

        let mut fundamental_cycles = Vec::new();
        let mut parent = vec![None; A20_DIMENSION];
        let mut depth = vec![0; A20_DIMENSION];

        let mut adj = vec![vec![]; A20_DIMENSION];
        for (edge_index, root) in roots.iter().enumerate() {
            if root.i < root.j {
                adj[root.i].push((root.j, edge_index));
                adj[root.j].push((root.i, edge_index));
            }
        }

        let mut queue = std::collections::VecDeque::new();
        let mut visited = vec![false; A20_DIMENSION];

        visited[0] = true;
        queue.push_back(0);

        while let Some(u) = queue.pop_front() {
            for &(v, edge_idx) in &adj[u] {
                if !visited[v] {
                    visited[v] = true;
                    parent[v] = Some((u, edge_idx));
                    depth[v] = depth[u] + 1;
                    queue.push_back(v);
                } else if parent[u].map_or(true, |(p, _)| p != v) && depth[u] >= depth[v] {
                    let mut cycle = vec![edge_idx];
                    let mut curr_u = u;
                    let mut curr_v = v;

                    while depth[curr_u] > depth[curr_v] {
                        let (p, e) = parent[curr_u].unwrap();
                        cycle.push(e);
                        curr_u = p;
                    }
                    while depth[curr_v] > depth[curr_u] {
                        let (p, e) = parent[curr_v].unwrap();
                        cycle.push(e);
                        curr_v = p;
                    }
                    while curr_u != curr_v {
                        let (p1, e1) = parent[curr_u].unwrap();
                        cycle.push(e1);
                        curr_u = p1;

                        let (p2, e2) = parent[curr_v].unwrap();
                        cycle.push(e2);
                        curr_v = p2;
                    }
                    fundamental_cycles.push(cycle);
                }
            }
        }

        Self {
            roots,
            fundamental_cycles,
        }
    }

    pub fn compute_dirichlet_energy(&self, state: &[f64; A20_DIMENSION]) -> f64 {
        let mut total_energy = 0.0;
        for root in &self.roots {
            let diff = root.apply_differential(state);
            total_energy += diff * diff;
        }
        total_energy * 0.5
    }

    pub fn compute_l1_defect_density(&self, sign_state: &[i8; A20_DIMENSION]) -> usize {
        let mut boundary_crossings = 0;
        for root in &self.roots {
            if root.i < root.j {
                if sign_state[root.i] != sign_state[root.j] {
                    boundary_crossings += 1;
                }
            }
        }
        boundary_crossings
    }

    pub fn compute_h1_cohomology(&self, edge_sign_field: &[i8]) -> usize {
        let mut frustrated_cycles = 0;
        for cycle in &self.fundamental_cycles {
            let mut parity = 1;
            for &edge_idx in cycle {
                parity *= edge_sign_field[edge_idx];
            }
            if parity == -1 {
                frustrated_cycles += 1;
            }
        }
        frustrated_cycles
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_a20_generation() {
        let lattice = A20RootLattice::build();
        assert_eq!(lattice.roots.len(), 420);

        let mut pos_count = 0;
        let mut neg_count = 0;
        for r in &lattice.roots {
            if r.i < r.j {
                pos_count += 1;
            } else {
                neg_count += 1;
            }
        }

        assert_eq!(pos_count, 210);
        assert_eq!(neg_count, 210);
    }

    #[test]
    fn test_l1_defect_geometry() {
        let lattice = A20RootLattice::build();

        let mut state = [1i8; A20_DIMENSION];
        state[0] = -1;

        let defect = lattice.compute_l1_defect_density(&state);

        assert_eq!(defect, 20);
    }
}
