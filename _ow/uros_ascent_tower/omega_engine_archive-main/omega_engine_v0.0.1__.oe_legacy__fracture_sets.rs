
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VoronoiPavement {
    pub vertices: Vec<usize>,
    pub edges: Vec<(usize, usize)>,
    pub faces: Vec<Vec<usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BettiNumbers {
    pub beta_0: usize,
    pub beta_1: usize,
    pub euler_char: i64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PercolationAnalysis {
    pub intact_betti: BettiNumbers,
    pub critical_fraction: f64,
    pub beta_0_at_critical: usize,
    pub betti_trajectory: Vec<(f64, usize, usize)>,
}

fn compute_beta_0(vertices: &[usize], edges: &[(usize, usize)]) -> usize {
    match vertices.iter().max() {
        None => 0,
        Some(&max_v) => {
            let n = max_v + 1;
            let mut parent: Vec<usize> = (0..n).collect();

            let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
                let mut root = x;
                while parent[root] != root {
                    root = parent[root];
                }
                let mut current = x;
                while current != root {
                    let next = parent[current];
                    parent[current] = root;
                    current = next;
                }
                root
            };

            edges.iter().for_each(|&(u, v)| {
                let ru = find(&mut parent, u);
                let rv = find(&mut parent, v);
                match ru != rv {
                    true => {
                        parent[ru] = rv;
                    }
                    false => {}
                }
            });

            vertices
                .iter()
                .map(|&v| find(&mut parent, v))
                .collect::<BTreeSet<_>>()
                .len()
        }
    }
}

pub fn betti_numbers(pavement: &VoronoiPavement) -> BettiNumbers {
    let v = pavement.vertices.len();
    let e = pavement.edges.len();
    let f = pavement.faces.len();
    let euler = v as i64 - e as i64 + f as i64;
    let b0 = compute_beta_0(&pavement.vertices, &pavement.edges);
    let b1 = (b0 as i64 - euler).max(0) as usize;

    BettiNumbers {
        beta_0: b0,
        beta_1: b1,
        euler_char: euler,
    }
}

pub fn is_flow_isolated(betti: &BettiNumbers) -> bool {
    betti.beta_1 == 0
}

pub fn percolation_sweep(
    pavement: &VoronoiPavement,
    removal_order: &[usize],
) -> PercolationAnalysis {
    let intact_betti = betti_numbers(pavement);
    let total_edges = pavement.edges.len();

    let mut active_edges: BTreeSet<usize> = (0..total_edges).collect();

    let mut trajectory: Vec<(f64, usize, usize)> = Vec::with_capacity(removal_order.len() + 1);
    trajectory.push((0.0, intact_betti.beta_0, intact_betti.beta_1));

    let mut critical_fraction = 1.0_f64;
    let mut beta_0_at_critical = intact_betti.beta_0;

    removal_order
        .iter()
        .enumerate()
        .for_each(|(step, &edge_idx)| {
            active_edges.remove(&edge_idx);
            let remaining: Vec<(usize, usize)> =
                active_edges.iter().map(|&i| pavement.edges[i]).collect();

            let b0 = compute_beta_0(&pavement.vertices, &remaining);
            let surviving_faces = pavement
                .faces
                .iter()
                .filter(|face| {
                    face.windows(2)
                        .map(|w| edge_index_of(pavement, w[0], w[1]))
                        .chain(std::iter::once(edge_index_of(
                            pavement,
                            *face.last().unwrap_or(&0),
                            *face.first().unwrap_or(&0),
                        )))
                        .all(|opt| opt.map_or(false, |idx| active_edges.contains(&idx)))
                })
                .count();

            let euler =
                pavement.vertices.len() as i64 - remaining.len() as i64 + surviving_faces as i64;
            let b1 = (b0 as i64 - euler).max(0) as usize;
            let frac = (step + 1) as f64 / total_edges as f64;

            trajectory.push((frac, b0, b1));

            match b1 == 0 && critical_fraction > frac {
                true => {
                    critical_fraction = frac;
                    beta_0_at_critical = b0;
                }
                false => {}
            }
        });

    PercolationAnalysis {
        intact_betti,
        critical_fraction,
        beta_0_at_critical,
        betti_trajectory: trajectory,
    }
}

fn edge_index_of(pavement: &VoronoiPavement, u: usize, v: usize) -> Option<usize> {
    pavement
        .edges
        .iter()
        .position(|&(a, b)| (a == u && b == v) || (a == v && b == u))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hexagonal_cell() -> VoronoiPavement {
        VoronoiPavement {
            vertices: vec![0, 1, 2, 3, 4, 5],
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
            faces: vec![vec![0, 1, 2, 3, 4, 5]],
        }
    }

    fn two_hexagons() -> VoronoiPavement {
        VoronoiPavement {
            vertices: vec![0, 1, 2, 3, 4, 5, 6, 7],
            edges: vec![
                (0, 1),
                (1, 2),
                (2, 3),
                (3, 4),
                (4, 5),
                (5, 0),
                (3, 6),
                (6, 7),
                (7, 2),
            ],
            faces: vec![vec![0, 1, 2, 3, 4, 5], vec![2, 3, 6, 7]],
        }
    }

    #[test]
    fn test_hexagon_betti() {
        let hex = hexagonal_cell();
        let b = betti_numbers(&hex);
        assert_eq!(b.beta_0, 1);
        assert_eq!(b.euler_char, 1);
    }

    #[test]
    fn test_two_hexagons_betti() {
        let hex2 = two_hexagons();
        let b = betti_numbers(&hex2);
        assert_eq!(b.beta_0, 1); // still connected
    }

    #[test]
    fn test_flow_isolated_no_cycles() {
        let path = VoronoiPavement {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2)],
            faces: vec![],
        };
        let b = betti_numbers(&path);
        assert_eq!(b.beta_0, 1);
        assert!(is_flow_isolated(&b));
    }

    #[test]
    fn test_empty_pavement() {
        let empty = VoronoiPavement {
            vertices: vec![],
            edges: vec![],
            faces: vec![],
        };
        let b = betti_numbers(&empty);
        assert_eq!(b.beta_0, 0);
        assert_eq!(b.beta_1, 0);
    }

    #[test]
    fn test_percolation_sweep_removes_all() {
        let hex = hexagonal_cell();
        let order: Vec<usize> = (0..hex.edges.len()).collect();
        let analysis = percolation_sweep(&hex, &order);
        let last = analysis.betti_trajectory.last().unwrap();
        assert_eq!(last.2, 0); // β₁ = 0
        assert!(analysis.critical_fraction <= 1.0);
    }
}
