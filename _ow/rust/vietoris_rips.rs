// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l337__vietoris_rips.rs bytes=8178 sha256=f44e0f6a04f22a5f290ca77f129a36c18dc0c612ad178b77ab1ce8bf2b4449ef
//! # L337 — Vietoris-Rips Complex
//!
//! **Operator:** `(points, ε) → simplicial complex`
//!
//! The Vietoris-Rips complex VR(X, ε) at scale ε is the clique complex of the
//! ε-neighborhood graph: a simplex σ = {x₀, …, xₖ} is in VR(X, ε) iff
//! d(xᵢ, xⱼ) ≤ ε for all pairs i, j.
//!
//! ```text
//! VR(X, ε) = { σ ⊂ X : diam(σ) ≤ ε }
//! ```
//!
//! For TDA, we build a **Rips filtration**: VR(X, ε₁) ⊂ VR(X, ε₂) ⊂ …
//! by varying ε from 0 to max_scale.
//!
//! ## Tower bridges
//! ```text
//! down → L003 (Comparison — metric distance computation)
//! up   → L336 (Persistent Homology — consumes the filtration)
//!        L340 (Reeb Graph — can use Rips as underlying complex)
//! ```

use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l336::persistent_homology::{FilteredSimplex, Filtration};

// ============================================================================
// Types
// ============================================================================

/// A point in ℝⁿ for Rips complex construction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Point {
    pub coords: Vec<f64>,
}

impl Point {
    /// Euclidean distance to another point.
    pub fn distance(&self, other: &Point) -> f64 {
        self.coords
            .iter()
            .zip(other.coords.iter())
            .map(|(a, b)| (a - b).powi(2))
            .sum::<f64>()
            .sqrt()
    }
}

/// Configuration for Rips complex construction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RipsConfig {
    /// Maximum simplex dimension to include (e.g., 2 = up to triangles).
    pub max_dimension: usize,
    /// Maximum filtration scale.
    pub max_scale: f64,
}

// ============================================================================
// Operator
// ============================================================================

/// Build the Vietoris-Rips filtration from a point cloud.
///
/// This is the core SEARCH operator:
/// ```text
/// vietoris_rips: (Vec<Point>, RipsConfig) → Filtration
/// ```
///
/// Returns a `Filtration` (from L336) ready for persistence computation.
pub fn build_rips_filtration(points: &[Point], config: &RipsConfig) -> Filtration {
    let n = points.len();
    let mut simplices: Vec<FilteredSimplex> = Vec::new();

    // 0-simplices (vertices): all born at t = 0
    for i in 0..n {
        simplices.push(FilteredSimplex {
            vertices: vec![i],
            filtration_value: 0.0,
        });
    }

    // Pairwise distance matrix (upper triangle)
    let mut dist = vec![vec![0.0_f64; n]; n];
    for i in 0..n {
        for j in (i + 1)..n {
            let d = points[i].distance(&points[j]);
            dist[i][j] = d;
            dist[j][i] = d;
        }
    }

    // 1-simplices (edges): born at their pairwise distance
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

    // Higher simplices via clique expansion (up to max_dimension)
    if config.max_dimension >= 2 {
        // Build adjacency at each scale by expanding cliques incrementally.
        // For each potential k-simplex, check if all (k choose 2) edges exist.
        expand_cliques(
            &dist,
            n,
            config.max_dimension,
            config.max_scale,
            &mut simplices,
        );
    }

    // Sort by (filtration_value, dimension, lexicographic vertices)
    simplices.sort_by(|a, b| {
        a.filtration_value
            .partial_cmp(&b.filtration_value)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.dimension().cmp(&b.dimension()))
            .then(a.vertices.cmp(&b.vertices))
    });

    Filtration { simplices }
}

/// Expand cliques to find k-simplices (k >= 2) up to max_dimension.
fn expand_cliques(
    dist: &[Vec<f64>],
    n: usize,
    max_dim: usize,
    max_scale: f64,
    simplices: &mut Vec<FilteredSimplex>,
) {
    // For small point clouds, enumerate cliques directly.
    // This is the Bron-Kerbosch approach bounded by max_dim.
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

                        // 3-simplices (tetrahedra)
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

// ============================================================================
// Tests
// ============================================================================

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
        // Three points forming an equilateral triangle with side ~1.0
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

        // Should have 3 vertices, 3 edges, 1 triangle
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

        // Distance = 10 > max_scale = 5, so only vertices, no edge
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

        // Filtration values should be non-decreasing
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l337__vietoris_rips.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vietoris_rips.rs bytes=5402 sha256=8518ba457460db7dd93c70d9def24f1481d69bafda4cff8fd8abbea5150a8de4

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__vietoris_rips.rs
