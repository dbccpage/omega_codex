// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l423_persistent_homology_porous_media__porous_media.rs bytes=15153 sha256=c8d0cb76ba6c90c31658f094eefef31d7987ab4de84dba1d3f46d1f7028a098f
//! --- yaml
//! title: persistent_homology_porous_media
//! file_name: porous_media.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Topological Data Analysis — Vietoris-Rips Persistent Homology
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L423 — Persistent Homology of Porous Media
//!
//! **Operator:** `PointCloud → PermeabilityBound`
//!
//! A sandstone reservoir is modeled as a 3D point cloud P of grain centroids.
//! Using persistent homology, construct the Vietoris-Rips filtration to
//! quantify the void space (pores) across structural length scales ε, and
//! establish a theoretical bound for fluid permeability k.
//!
//! As the filtration parameter ε grows, 2-cycles (voids) are born at ε_born
//! and die at ε_died. The persistence landscape L of Betti-2 (β₂) features
//! captures the distribution of pore throat sizes. Permeability k is bounded
//! by the integral of the longest-lived β₂ features.
//!
//! ```text
//! PointCloud →[VR filtration]→ FilteredComplex →[persistence]→ Barcode
//!   →[β₂ landscape]→ PersistenceLandscape →[integrate]→ PermeabilityBound
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L336 (Persistent Homology — core persistence algorithm)
//!        L023 (Algebraic Topology — homology groups, Betti numbers)
//! up   → L422 (Fault Network Homeomorphism — structural equivalence)
//!        L425 (Euler Characteristic of a Stratum — surface invariants)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A point in 3D Euclidean space representing a grain centroid.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Point3D {
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

impl Point3D {
    /// Euclidean distance between two points.
    pub fn distance(&self, other: &Point3D) -> f64 {
        ((self.x - other.x).powi(2) + (self.y - other.y).powi(2) + (self.z - other.z).powi(2))
            .sqrt()
    }
}

/// A simplex in the Vietoris-Rips filtration, tagged with birth scale.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct VRSimplex {
    /// Sorted vertex indices.
    pub vertices: Vec<usize>,
    /// The filtration value ε at which this simplex enters.
    pub birth_scale: f64,
}

impl VRSimplex {
    /// Dimension of this simplex (0 = vertex, 1 = edge, ...).
    pub fn dimension(&self) -> usize {
        match self.vertices.is_empty() {
            true => 0,
            false => self.vertices.len() - 1,
        }
    }
}

/// A persistence interval recording a topological feature's lifetime.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PoreInterval {
    /// Homological dimension (0 = component, 1 = tunnel, 2 = void).
    pub dimension: usize,
    /// Scale at which the feature is born.
    pub birth: f64,
    /// Scale at which the feature dies (None = essential/infinite).
    pub death: Option<f64>,
}

impl PoreInterval {
    /// Persistence (lifetime) of this feature.
    pub fn persistence(&self) -> f64 {
        match self.death {
            Some(d) => d - self.birth,
            None => f64::INFINITY,
        }
    }

    /// Midpoint of the interval (birth + persistence/2).
    pub fn midpoint(&self) -> f64 {
        match self.death {
            Some(d) => (self.birth + d) / 2.0,
            None => f64::INFINITY,
        }
    }
}

/// The persistence barcode of a porous medium.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PoreBarcode {
    pub intervals: Vec<PoreInterval>,
}

/// Theoretical permeability bound derived from persistent homology.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PermeabilityBound {
    /// Total β₂ persistence integral (sum of void lifetimes).
    pub beta2_persistence_integral: f64,
    /// Maximum pore throat radius (longest β₂ interval midpoint).
    pub max_pore_throat: f64,
    /// Estimated upper bound on permeability k (in units of ε²).
    pub k_upper_bound: f64,
    /// Number of macroscopic voids (β₂ intervals with persistence > threshold).
    pub macro_void_count: usize,
}

// ============================================================================
// Operators (pure morphisms)
// ============================================================================

/// Compute the pairwise distance matrix of a point cloud.
///
/// ```text
/// distance_matrix: &[Point3D] → Vec<Vec<f64>>
/// ```
pub fn distance_matrix(points: &[Point3D]) -> Vec<Vec<f64>> {
    points
        .iter()
        .map(|p| points.iter().map(|q| p.distance(q)).collect())
        .collect()
}

/// Build the Vietoris-Rips filtration up to dimension `max_dim` and scale `max_eps`.
///
/// ```text
/// vr_filtration: (&[Point3D], max_dim, max_eps) → Vec<VRSimplex>
/// ```
///
/// Returns simplices sorted by (birth_scale, dimension, lexicographic).
pub fn vr_filtration(points: &[Point3D], max_dim: usize, max_eps: f64) -> Vec<VRSimplex> {
    let dist = distance_matrix(points);
    let n = points.len();

    // 0-simplices: all vertices born at ε = 0
    let vertices: Vec<VRSimplex> = (0..n)
        .map(|i| VRSimplex {
            vertices: vec![i],
            birth_scale: 0.0,
        })
        .collect();

    // 1-simplices: edges born at the pairwise distance
    let dist_ref = &dist;
    let edges: Vec<VRSimplex> = (0..n)
        .flat_map(|i| {
            (i + 1..n).filter_map(move |j| {
                let d = dist_ref[i][j];
                match d <= max_eps {
                    true => Some(VRSimplex {
                        vertices: vec![i, j],
                        birth_scale: d,
                    }),
                    false => None,
                }
            })
        })
        .collect();

    // Higher simplices: a k-simplex enters at max pairwise distance of its vertices
    let higher: Vec<VRSimplex> = match max_dim >= 2 {
        true => build_higher_simplices(&dist, n, max_dim, max_eps),
        false => vec![],
    };

    let mut all: Vec<VRSimplex> = vertices.into_iter().chain(edges).chain(higher).collect();

    all.sort_by(|a, b| {
        a.birth_scale
            .partial_cmp(&b.birth_scale)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.dimension().cmp(&b.dimension()))
            .then_with(|| a.vertices.cmp(&b.vertices))
    });

    all
}

/// Build simplices of dimension 2..=max_dim via clique enumeration.
fn build_higher_simplices(
    dist: &[Vec<f64>],
    n: usize,
    max_dim: usize,
    max_eps: f64,
) -> Vec<VRSimplex> {
    // 2-simplices (triangles)
    let mut result: Vec<VRSimplex> = (0..n)
        .flat_map(|i| {
            (i + 1..n).flat_map(move |j| {
                (j + 1..n).filter_map(move |k| {
                    let birth = dist[i][j].max(dist[i][k]).max(dist[j][k]);
                    match birth <= max_eps {
                        true => Some(VRSimplex {
                            vertices: vec![i, j, k],
                            birth_scale: birth,
                        }),
                        false => None,
                    }
                })
            })
        })
        .collect();

    // 3-simplices (tetrahedra), if requested
    match max_dim >= 3 {
        true => {
            let tets: Vec<VRSimplex> = (0..n)
                .flat_map(|i| {
                    (i + 1..n).flat_map(move |j| {
                        (j + 1..n).flat_map(move |k| {
                            (k + 1..n).filter_map(move |l| {
                                let birth = [
                                    dist[i][j], dist[i][k], dist[i][l], dist[j][k], dist[j][l],
                                    dist[k][l],
                                ]
                                .iter()
                                .copied()
                                .fold(f64::NEG_INFINITY, f64::max);
                                match birth <= max_eps {
                                    true => Some(VRSimplex {
                                        vertices: vec![i, j, k, l],
                                        birth_scale: birth,
                                    }),
                                    false => None,
                                }
                            })
                        })
                    })
                })
                .collect();
            result.extend(tets);
        }
        false => {}
    };

    result
}

/// Extract β₂ (void) intervals from a barcode.
///
/// ```text
/// beta2_intervals: &PoreBarcode → Vec<&PoreInterval>
/// ```
pub fn beta2_intervals(barcode: &PoreBarcode) -> Vec<&PoreInterval> {
    barcode
        .intervals
        .iter()
        .filter(|iv| iv.dimension == 2)
        .collect()
}

/// Compute the persistence landscape integral for a given dimension.
///
/// The integral of the persistence landscape is the sum of all
/// persistence values (death - birth) for features of that dimension.
///
/// ```text
/// persistence_integral: (&PoreBarcode, dim) → f64
/// ```
pub fn persistence_integral(barcode: &PoreBarcode, dim: usize) -> f64 {
    barcode
        .intervals
        .iter()
        .filter(|iv| iv.dimension == dim)
        .filter_map(|iv| iv.death.map(|d| d - iv.birth))
        .fold(0.0, |acc, p| acc + p)
}

/// Compute the permeability bound from a pore barcode.
///
/// The core COMPUTE operator:
/// ```text
/// permeability_bound: (&PoreBarcode, persistence_threshold) → PermeabilityBound
/// ```
///
/// Permeability is bounded by the β₂ persistence integral (total void
/// lifetime), normalized by the maximum pore throat scale. Features
/// with persistence below `threshold` are treated as noise.
pub fn permeability_bound(barcode: &PoreBarcode, threshold: f64) -> PermeabilityBound {
    let significant_voids: Vec<&PoreInterval> = barcode
        .intervals
        .iter()
        .filter(|iv| iv.dimension == 2)
        .filter(|iv| iv.persistence() > threshold)
        .collect();

    let integral = significant_voids
        .iter()
        .filter_map(|iv| iv.death.map(|d| d - iv.birth))
        .fold(0.0, |acc, p| acc + p);

    let max_throat = significant_voids
        .iter()
        .filter_map(|iv| iv.death.map(|d| (iv.birth + d) / 2.0))
        .fold(0.0_f64, |acc, m| acc.max(m));

    // k ≤ C · (persistence_integral) · (max_pore_throat)²
    // with C = 1/(8π) from Kozeny-Carman analogy
    let k_bound = match max_throat > 0.0 {
        true => integral * max_throat.powi(2) / (8.0 * std::f64::consts::PI),
        false => 0.0,
    };

    PermeabilityBound {
        beta2_persistence_integral: integral,
        max_pore_throat: max_throat,
        k_upper_bound: k_bound,
        macro_void_count: significant_voids.len(),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a simple tetrahedron of 4 points.
    fn tetrahedron_cloud() -> Vec<Point3D> {
        vec![
            Point3D {
                x: 0.0,
                y: 0.0,
                z: 0.0,
            },
            Point3D {
                x: 1.0,
                y: 0.0,
                z: 0.0,
            },
            Point3D {
                x: 0.5,
                y: 0.866,
                z: 0.0,
            },
            Point3D {
                x: 0.5,
                y: 0.289,
                z: 0.816,
            },
        ]
    }

    #[test]
    fn test_distance_symmetry() {
        let pts = tetrahedron_cloud();
        let dm = distance_matrix(&pts);
        // Symmetry: d(i,j) = d(j,i)
        (0..pts.len()).for_each(|i| {
            (0..pts.len()).for_each(|j| {
                assert!((dm[i][j] - dm[j][i]).abs() < 1e-10);
            });
        });
    }

    #[test]
    fn test_distance_zero_diagonal() {
        let pts = tetrahedron_cloud();
        let dm = distance_matrix(&pts);
        (0..pts.len()).for_each(|i| {
            assert!(dm[i][i].abs() < 1e-15);
        });
    }

    #[test]
    fn test_vr_filtration_vertices_first() {
        let pts = tetrahedron_cloud();
        let filt = vr_filtration(&pts, 2, 2.0);
        // All vertices born at 0
        let vertex_births: Vec<f64> = filt
            .iter()
            .filter(|s| s.dimension() == 0)
            .map(|s| s.birth_scale)
            .collect();
        assert!(vertex_births.iter().all(|&b| b == 0.0));
        // Edges born after vertices
        let edge_births: Vec<f64> = filt
            .iter()
            .filter(|s| s.dimension() == 1)
            .map(|s| s.birth_scale)
            .collect();
        assert!(edge_births.iter().all(|&b| b > 0.0));
    }

    #[test]
    fn test_persistence_integral_empty() {
        let barcode = PoreBarcode { intervals: vec![] };
        assert!(persistence_integral(&barcode, 2).abs() < 1e-15);
    }

    #[test]
    fn test_permeability_bound_no_voids() {
        let barcode = PoreBarcode {
            intervals: vec![PoreInterval {
                dimension: 0,
                birth: 0.0,
                death: Some(1.0),
            }],
        };
        let bound = permeability_bound(&barcode, 0.0);
        assert_eq!(bound.macro_void_count, 0);
        assert!(bound.k_upper_bound.abs() < 1e-15);
    }

    #[test]
    fn test_permeability_bound_with_voids() {
        let barcode = PoreBarcode {
            intervals: vec![
                PoreInterval {
                    dimension: 2,
                    birth: 1.0,
                    death: Some(3.0),
                },
                PoreInterval {
                    dimension: 2,
                    birth: 2.0,
                    death: Some(5.0),
                },
            ],
        };
        let bound = permeability_bound(&barcode, 0.5);
        assert_eq!(bound.macro_void_count, 2);
        assert!(bound.beta2_persistence_integral > 0.0);
        assert!(bound.k_upper_bound > 0.0);
    }

    #[test]
    fn test_pore_interval_persistence() {
        let finite = PoreInterval {
            dimension: 2,
            birth: 1.0,
            death: Some(4.0),
        };
        assert!((finite.persistence() - 3.0).abs() < 1e-10);

        let essential = PoreInterval {
            dimension: 2,
            birth: 1.0,
            death: None,
        };
        assert!(essential.persistence().is_infinite());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l423_persistent_homology_porous_media__porous_media.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__porous_media.rs bytes=10097 sha256=096232dec6094801bbf714ad71c9604df65791a406c3567d9c94f222685b7617

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Point3D {
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

impl Point3D {
    pub fn distance(&self, other: &Point3D) -> f64 {
        ((self.x - other.x).powi(2) + (self.y - other.y).powi(2) + (self.z - other.z).powi(2))
            .sqrt()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct VRSimplex {
    pub vertices: Vec<usize>,
    pub birth_scale: f64,
}

impl VRSimplex {
    pub fn dimension(&self) -> usize {
        match self.vertices.is_empty() {
            true => 0,
            false => self.vertices.len() - 1,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PoreInterval {
    pub dimension: usize,
    pub birth: f64,
    pub death: Option<f64>,
}

impl PoreInterval {
    pub fn persistence(&self) -> f64 {
        match self.death {
            Some(d) => d - self.birth,
            None => f64::INFINITY,
        }
    }

    pub fn midpoint(&self) -> f64 {
        match self.death {
            Some(d) => (self.birth + d) / 2.0,
            None => f64::INFINITY,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PoreBarcode {
    pub intervals: Vec<PoreInterval>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PermeabilityBound {
    pub beta2_persistence_integral: f64,
    pub max_pore_throat: f64,
    pub k_upper_bound: f64,
    pub macro_void_count: usize,
}

pub fn distance_matrix(points: &[Point3D]) -> Vec<Vec<f64>> {
    points
        .iter()
        .map(|p| points.iter().map(|q| p.distance(q)).collect())
        .collect()
}

pub fn vr_filtration(points: &[Point3D], max_dim: usize, max_eps: f64) -> Vec<VRSimplex> {
    let dist = distance_matrix(points);
    let n = points.len();

    let vertices: Vec<VRSimplex> = (0..n)
        .map(|i| VRSimplex {
            vertices: vec![i],
            birth_scale: 0.0,
        })
        .collect();

    let dist_ref = &dist;
    let edges: Vec<VRSimplex> = (0..n)
        .flat_map(|i| {
            (i + 1..n).filter_map(move |j| {
                let d = dist_ref[i][j];
                match d <= max_eps {
                    true => Some(VRSimplex {
                        vertices: vec![i, j],
                        birth_scale: d,
                    }),
                    false => None,
                }
            })
        })
        .collect();

    let higher: Vec<VRSimplex> = match max_dim >= 2 {
        true => build_higher_simplices(&dist, n, max_dim, max_eps),
        false => vec![],
    };

    let mut all: Vec<VRSimplex> = vertices.into_iter().chain(edges).chain(higher).collect();

    all.sort_by(|a, b| {
        a.birth_scale
            .partial_cmp(&b.birth_scale)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.dimension().cmp(&b.dimension()))
            .then_with(|| a.vertices.cmp(&b.vertices))
    });

    all
}

fn build_higher_simplices(
    dist: &[Vec<f64>],
    n: usize,
    max_dim: usize,
    max_eps: f64,
) -> Vec<VRSimplex> {
    let mut result: Vec<VRSimplex> = (0..n)
        .flat_map(|i| {
            (i + 1..n).flat_map(move |j| {
                (j + 1..n).filter_map(move |k| {
                    let birth = dist[i][j].max(dist[i][k]).max(dist[j][k]);
                    match birth <= max_eps {
                        true => Some(VRSimplex {
                            vertices: vec![i, j, k],
                            birth_scale: birth,
                        }),
                        false => None,
                    }
                })
            })
        })
        .collect();

    match max_dim >= 3 {
        true => {
            let tets: Vec<VRSimplex> = (0..n)
                .flat_map(|i| {
                    (i + 1..n).flat_map(move |j| {
                        (j + 1..n).flat_map(move |k| {
                            (k + 1..n).filter_map(move |l| {
                                let birth = [
                                    dist[i][j], dist[i][k], dist[i][l], dist[j][k], dist[j][l],
                                    dist[k][l],
                                ]
                                .iter()
                                .copied()
                                .fold(f64::NEG_INFINITY, f64::max);
                                match birth <= max_eps {
                                    true => Some(VRSimplex {
                                        vertices: vec![i, j, k, l],
                                        birth_scale: birth,
                                    }),
                                    false => None,
                                }
                            })
                        })
                    })
                })
                .collect();
            result.extend(tets);
        }
        false => {}
    };

    result
}

pub fn beta2_intervals(barcode: &PoreBarcode) -> Vec<&PoreInterval> {
    barcode
        .intervals
        .iter()
        .filter(|iv| iv.dimension == 2)
        .collect()
}

pub fn persistence_integral(barcode: &PoreBarcode, dim: usize) -> f64 {
    barcode
        .intervals
        .iter()
        .filter(|iv| iv.dimension == dim)
        .filter_map(|iv| iv.death.map(|d| d - iv.birth))
        .fold(0.0, |acc, p| acc + p)
}

pub fn permeability_bound(barcode: &PoreBarcode, threshold: f64) -> PermeabilityBound {
    let significant_voids: Vec<&PoreInterval> = barcode
        .intervals
        .iter()
        .filter(|iv| iv.dimension == 2)
        .filter(|iv| iv.persistence() > threshold)
        .collect();

    let integral = significant_voids
        .iter()
        .filter_map(|iv| iv.death.map(|d| d - iv.birth))
        .fold(0.0, |acc, p| acc + p);

    let max_throat = significant_voids
        .iter()
        .filter_map(|iv| iv.death.map(|d| (iv.birth + d) / 2.0))
        .fold(0.0_f64, |acc, m| acc.max(m));

    let k_bound = match max_throat > 0.0 {
        true => integral * max_throat.powi(2) / (8.0 * std::f64::consts::PI),
        false => 0.0,
    };

    PermeabilityBound {
        beta2_persistence_integral: integral,
        max_pore_throat: max_throat,
        k_upper_bound: k_bound,
        macro_void_count: significant_voids.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tetrahedron_cloud() -> Vec<Point3D> {
        vec![
            Point3D {
                x: 0.0,
                y: 0.0,
                z: 0.0,
            },
            Point3D {
                x: 1.0,
                y: 0.0,
                z: 0.0,
            },
            Point3D {
                x: 0.5,
                y: 0.866,
                z: 0.0,
            },
            Point3D {
                x: 0.5,
                y: 0.289,
                z: 0.816,
            },
        ]
    }

    #[test]
    fn test_distance_symmetry() {
        let pts = tetrahedron_cloud();
        let dm = distance_matrix(&pts);
        (0..pts.len()).for_each(|i| {
            (0..pts.len()).for_each(|j| {
                assert!((dm[i][j] - dm[j][i]).abs() < 1e-10);
            });
        });
    }

    #[test]
    fn test_distance_zero_diagonal() {
        let pts = tetrahedron_cloud();
        let dm = distance_matrix(&pts);
        (0..pts.len()).for_each(|i| {
            assert!(dm[i][i].abs() < 1e-15);
        });
    }

    #[test]
    fn test_vr_filtration_vertices_first() {
        let pts = tetrahedron_cloud();
        let filt = vr_filtration(&pts, 2, 2.0);
        let vertex_births: Vec<f64> = filt
            .iter()
            .filter(|s| s.dimension() == 0)
            .map(|s| s.birth_scale)
            .collect();
        assert!(vertex_births.iter().all(|&b| b == 0.0));
        let edge_births: Vec<f64> = filt
            .iter()
            .filter(|s| s.dimension() == 1)
            .map(|s| s.birth_scale)
            .collect();
        assert!(edge_births.iter().all(|&b| b > 0.0));
    }

    #[test]
    fn test_persistence_integral_empty() {
        let barcode = PoreBarcode { intervals: vec![] };
        assert!(persistence_integral(&barcode, 2).abs() < 1e-15);
    }

    #[test]
    fn test_permeability_bound_no_voids() {
        let barcode = PoreBarcode {
            intervals: vec![PoreInterval {
                dimension: 0,
                birth: 0.0,
                death: Some(1.0),
            }],
        };
        let bound = permeability_bound(&barcode, 0.0);
        assert_eq!(bound.macro_void_count, 0);
        assert!(bound.k_upper_bound.abs() < 1e-15);
    }

    #[test]
    fn test_permeability_bound_with_voids() {
        let barcode = PoreBarcode {
            intervals: vec![
                PoreInterval {
                    dimension: 2,
                    birth: 1.0,
                    death: Some(3.0),
                },
                PoreInterval {
                    dimension: 2,
                    birth: 2.0,
                    death: Some(5.0),
                },
            ],
        };
        let bound = permeability_bound(&barcode, 0.5);
        assert_eq!(bound.macro_void_count, 2);
        assert!(bound.beta2_persistence_integral > 0.0);
        assert!(bound.k_upper_bound > 0.0);
    }

    #[test]
    fn test_pore_interval_persistence() {
        let finite = PoreInterval {
            dimension: 2,
            birth: 1.0,
            death: Some(4.0),
        };
        assert!((finite.persistence() - 3.0).abs() < 1e-10);

        let essential = PoreInterval {
            dimension: 2,
            birth: 1.0,
            death: None,
        };
        assert!(essential.persistence().is_infinite());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__porous_media.rs
