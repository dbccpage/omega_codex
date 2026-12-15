
use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l336::persistent_homology::{FilteredSimplex, Filtration};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Point {
    pub coords: Vec<f64>,
}

impl Point {
    pub fn distance(&self, other: &Point) -> f64 {
        self.coords
            .iter()
            .zip(other.coords.iter())
            .map(|(a, b)| (a - b).powi(2))
            .sum::<f64>()
            .sqrt()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RipsConfig {
    pub max_dimension: usize,
    pub max_scale: f64,
}

pub fn build_rips_filtration(points: &[Point], config: &RipsConfig) -> Filtration {
    let n = points.len();
    let mut simplices: Vec<FilteredSimplex> = Vec::new();

    for i in 0..n {
        simplices.push(FilteredSimplex {
            vertices: vec![i],
            filtration_value: 0.0,
        });
    }

    let mut dist = vec![vec![0.0_f64; n]; n];
    for i in 0..n {
        for j in (i + 1)..n {
            let d = points[i].distance(&points[j]);
            dist[i][j] = d;
            dist[j][i] = d;
        }
    }

    let mut edges: Vec<(usize, usize, f64)> = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            if dist[i][j] <= config.max_scale {
                edges.push((i, j, dist[i][j]));
                simplices.push(FilteredSimplex {
                    vertices: vec![i, j],
                    filtration_value: dist[i][j],
                });
            }
        }
    }

    if config.max_dimension >= 2 {
        expand_cliques(
            &dist,
            n,
            config.max_dimension,
            config.max_scale,
            &mut simplices,
        );
    }

    simplices.sort_by(|a, b| {
        a.filtration_value
            .partial_cmp(&b.filtration_value)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.dimension().cmp(&b.dimension()))
            .then(a.vertices.cmp(&b.vertices))
    });

    Filtration { simplices }
}

fn expand_cliques(
    dist: &[Vec<f64>],
    n: usize,
    max_dim: usize,
    max_scale: f64,
    simplices: &mut Vec<FilteredSimplex>,
) {
    if max_dim >= 2 && n >= 3 {
        for i in 0..n {
            for j in (i + 1)..n {
                if dist[i][j] > max_scale {
                    continue;
                }
                for k in (j + 1)..n {
                    let diam = dist[i][j].max(dist[i][k]).max(dist[j][k]);
                    if diam <= max_scale {
                        simplices.push(FilteredSimplex {
                            vertices: vec![i, j, k],
                            filtration_value: diam,
                        });

                        if max_dim >= 3 {
                            for l in (k + 1)..n {
                                let diam4 = diam.max(dist[i][l]).max(dist[j][l]).max(dist[k][l]);
                                if diam4 <= max_scale {
                                    simplices.push(FilteredSimplex {
                                        vertices: vec![i, j, k, l],
                                        filtration_value: diam4,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_point(coords: &[f64]) -> Point {
        Point {
            coords: coords.to_vec(),
        }
    }

    #[test]
    fn test_rips_on_triangle() {
        let points = vec![
            make_point(&[0.0, 0.0]),
            make_point(&[1.0, 0.0]),
            make_point(&[0.5, 0.866]),
        ];
        let config = RipsConfig {
            max_dimension: 2,
            max_scale: 1.5,
        };
        let filtration = build_rips_filtration(&points, &config);

        let dims: Vec<usize> = filtration.simplices.iter().map(|s| s.dimension()).collect();
        assert_eq!(dims.iter().filter(|&&d| d == 0).count(), 3);
        assert_eq!(dims.iter().filter(|&&d| d == 1).count(), 3);
        assert_eq!(dims.iter().filter(|&&d| d == 2).count(), 1);
    }

    #[test]
    fn test_rips_respects_max_scale() {
        let points = vec![make_point(&[0.0]), make_point(&[10.0])];
        let config = RipsConfig {
            max_dimension: 1,
            max_scale: 5.0,
        };
        let filtration = build_rips_filtration(&points, &config);

        assert_eq!(filtration.simplices.len(), 2);
    }

    #[test]
    fn test_filtration_ordering() {
        let points = vec![
            make_point(&[0.0, 0.0]),
            make_point(&[1.0, 0.0]),
            make_point(&[2.0, 0.0]),
        ];
        let config = RipsConfig {
            max_dimension: 1,
            max_scale: 3.0,
        };
        let filtration = build_rips_filtration(&points, &config);

        for w in filtration.simplices.windows(2) {
            assert!(w[0].filtration_value <= w[1].filtration_value);
        }
    }

    #[test]
    fn test_euclidean_distance() {
        let a = make_point(&[0.0, 0.0]);
        let b = make_point(&[3.0, 4.0]);
        assert!((a.distance(&b) - 5.0).abs() < 1e-10);
    }
}
