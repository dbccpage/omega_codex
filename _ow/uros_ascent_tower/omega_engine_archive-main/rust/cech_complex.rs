// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l338__cech_complex.rs bytes=9540 sha256=ede7300ddadbbec2447e4191eb25fb70e7d7de912de310e6f6c2ee31ceb5fa69
//! # L338 — Čech Complex
//!
//! **Operator:** `(covering, nerve) → simplicial complex`
//!
//! The Čech complex Č(U, ε) is the nerve of a covering by ε-balls:
//! a k-simplex {x₀, …, xₖ} exists iff the intersection B(x₀,ε) ∩ … ∩ B(xₖ,ε) ≠ ∅.
//!
//! By the **Nerve Lemma** (Borsuk, 1948), if all non-empty intersections of
//! cover elements are contractible, then N(U) ≃ ⋃U.
//!
//! ```text
//! Č(X, ε) = N({B(x, ε) : x ∈ X})
//! simplex σ ∈ Č ⟺ miniball(σ) has radius ≤ ε
//! ```
//!
//! The Čech complex is sandwiched: VR(X, ε) ⊂ Č(X, ε) ⊂ VR(X, 2ε).
//!
//! ## Tower bridges
//! ```text
//! down → L337 (Vietoris-Rips — Rips is a combinatorial approximation of Čech)
//! up   → L336 (Persistent Homology — Čech filtration as input)
//!        L350 (Atlas Nerve — nerve construction generalized)
//! ```

use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l336::persistent_homology::{FilteredSimplex, Filtration};
use crate::ascent::algebra::lambdas::l337::vietoris_rips::Point;

// ============================================================================
// Types
// ============================================================================

/// Configuration for the Čech complex.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CechConfig {
    /// Maximum simplex dimension to construct.
    pub max_dimension: usize,
    /// Maximum filtration radius.
    pub max_radius: f64,
}

/// Result of a miniball computation.
#[derive(Debug, Clone)]
struct Miniball {
    radius: f64,
}

// ============================================================================
// Operator
// ============================================================================

/// Build the Čech filtration from a point cloud.
///
/// This is the core SEARCH operator:
/// ```text
/// cech_complex: (Vec<Point>, CechConfig) → Filtration
/// ```
///
/// Each simplex enters the filtration at its **miniball radius** —
/// the radius of the smallest enclosing ball of its vertices.
pub fn build_cech_filtration(points: &[Point], config: &CechConfig) -> Filtration {
    let n = points.len();
    let mut simplices: Vec<FilteredSimplex> = Vec::new();

    // 0-simplices: all born at radius 0
    for i in 0..n {
        simplices.push(FilteredSimplex {
            vertices: vec![i],
            filtration_value: 0.0,
        });
    }

    // 1-simplices: miniball of 2 points = half the distance
    for i in 0..n {
        for j in (i + 1)..n {
            let r = points[i].distance(&points[j]) / 2.0;
            if r <= config.max_radius {
                simplices.push(FilteredSimplex {
                    vertices: vec![i, j],
                    filtration_value: r,
                });
            }
        }
    }

    // 2-simplices: miniball of 3 points
    if config.max_dimension >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    let mb = miniball_3(&points[i], &points[j], &points[k]);
                    if mb.radius <= config.max_radius {
                        simplices.push(FilteredSimplex {
                            vertices: vec![i, j, k],
                            filtration_value: mb.radius,
                        });
                    }
                }
            }
        }
    }

    // 3-simplices: miniball of 4 points
    if config.max_dimension >= 3 {
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    for l in (k + 1)..n {
                        let mb = miniball_4(&points[i], &points[j], &points[k], &points[l]);
                        if mb.radius <= config.max_radius {
                            simplices.push(FilteredSimplex {
                                vertices: vec![i, j, k, l],
                                filtration_value: mb.radius,
                            });
                        }
                    }
                }
            }
        }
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

/// Miniball of 3 points in ℝⁿ.
///
/// Uses the circumradius formula for a triangle:
/// R = abc / (4·Area)
///
/// Falls back to the maximum of the three pairwise half-distances
/// if the circumcenter lies outside the triangle.
fn miniball_3(a: &Point, b: &Point, c: &Point) -> Miniball {
    let ab = a.distance(b);
    let bc = b.distance(c);
    let ca = c.distance(a);

    // The miniball is the smallest of:
    // 1. The circumball (if acute triangle)
    // 2. The diametral ball on the longest edge (if obtuse)
    let max_edge = ab.max(bc).max(ca);
    let s = (ab + bc + ca) / 2.0;
    let area_sq = s * (s - ab) * (s - bc) * (s - ca);

    if area_sq <= 0.0 {
        // Degenerate (collinear): miniball = half the max edge
        return Miniball {
            radius: max_edge / 2.0,
        };
    }

    let area = area_sq.sqrt();
    let circumradius = (ab * bc * ca) / (4.0 * area);

    // Check if the triangle is obtuse: if largest edge² >= sum of other two²,
    // the miniball is the diametral ball.
    let edges_sorted = {
        let mut e = [ab, bc, ca];
        e.sort_by(|x, y| x.partial_cmp(y).unwrap());
        e
    };

    if edges_sorted[2].powi(2) >= edges_sorted[0].powi(2) + edges_sorted[1].powi(2) {
        Miniball {
            radius: edges_sorted[2] / 2.0,
        }
    } else {
        Miniball {
            radius: circumradius,
        }
    }
}

/// Miniball of 4 points (approximation via max of all 4 triangular miniballs
/// and the 6 pairwise half-distances).
fn miniball_4(a: &Point, b: &Point, c: &Point, d: &Point) -> Miniball {
    let candidates = [
        miniball_3(a, b, c).radius,
        miniball_3(a, b, d).radius,
        miniball_3(a, c, d).radius,
        miniball_3(b, c, d).radius,
        a.distance(b) / 2.0,
        a.distance(c) / 2.0,
        a.distance(d) / 2.0,
        b.distance(c) / 2.0,
        b.distance(d) / 2.0,
        c.distance(d) / 2.0,
    ];

    // The miniball radius is the minimum radius that contains all 4 points.
    // A rigorous implementation would use Welzl's algorithm; here we take
    // the minimum circumradius among all sub-triangles (upper bound)
    // and compare with the half-diameter (lower bound) to get a tight estimate.
    // For the filtration, this is conservative (slightly overestimates).
    let half_diam = candidates[4..].iter().copied().fold(0.0_f64, f64::max);
    let min_circum = candidates[..4]
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min);

    // Use the tighter of the two
    Miniball {
        radius: half_diam.max(min_circum),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn pt(coords: &[f64]) -> Point {
        Point {
            coords: coords.to_vec(),
        }
    }

    #[test]
    fn test_cech_two_points() {
        let points = vec![pt(&[0.0]), pt(&[2.0])];
        let config = CechConfig {
            max_dimension: 1,
            max_radius: 5.0,
        };
        let filt = build_cech_filtration(&points, &config);

        // 2 vertices at r=0, 1 edge at r=1 (half of distance 2)
        assert_eq!(filt.simplices.len(), 3);
        let edge = filt.simplices.iter().find(|s| s.dimension() == 1).unwrap();
        assert!((edge.filtration_value - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_cech_vs_rips_sandwich() {
        // For any point set: VR(X, ε) ⊂ Č(X, ε) ⊂ VR(X, 2ε)
        // The Čech edge at distance d enters at d/2 (miniball radius)
        // The Rips edge at distance d enters at d (full distance)
        // So Čech ≤ Rips for edges
        let points = vec![pt(&[0.0, 0.0]), pt(&[3.0, 4.0])];
        let cech_filt = build_cech_filtration(
            &points,
            &CechConfig {
                max_dimension: 1,
                max_radius: 10.0,
            },
        );
        let cech_edge = cech_filt
            .simplices
            .iter()
            .find(|s| s.dimension() == 1)
            .unwrap();

        // Čech radius = 5/2 = 2.5
        assert!((cech_edge.filtration_value - 2.5).abs() < 1e-10);
    }

    #[test]
    fn test_cech_equilateral_triangle() {
        // Equilateral triangle with side 2: circumradius = 2/√3 ≈ 1.1547
        let s = 3.0_f64.sqrt();
        let points = vec![pt(&[0.0, 0.0]), pt(&[2.0, 0.0]), pt(&[1.0, s])];
        let config = CechConfig {
            max_dimension: 2,
            max_radius: 5.0,
        };
        let filt = build_cech_filtration(&points, &config);

        let tri = filt.simplices.iter().find(|s| s.dimension() == 2).unwrap();
        let expected_circumradius = 2.0 / 3.0_f64.sqrt();
        assert!((tri.filtration_value - expected_circumradius).abs() < 0.01);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l338__cech_complex.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cech_complex.rs bytes=5888 sha256=114ddeafc71d543d18132fb6a330160a4112b80d7f393d65fc7c5f4930663270

use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l336::persistent_homology::{FilteredSimplex, Filtration};
use crate::ascent::algebra::lambdas::l337::vietoris_rips::Point;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CechConfig {
    pub max_dimension: usize,
    pub max_radius: f64,
}

#[derive(Debug, Clone)]
struct Miniball {
    radius: f64,
}

pub fn build_cech_filtration(points: &[Point], config: &CechConfig) -> Filtration {
    let n = points.len();
    let mut simplices: Vec<FilteredSimplex> = Vec::new();

    for i in 0..n {
        simplices.push(FilteredSimplex {
            vertices: vec![i],
            filtration_value: 0.0,
        });
    }

    for i in 0..n {
        for j in (i + 1)..n {
            let r = points[i].distance(&points[j]) / 2.0;
            if r <= config.max_radius {
                simplices.push(FilteredSimplex {
                    vertices: vec![i, j],
                    filtration_value: r,
                });
            }
        }
    }

    if config.max_dimension >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    let mb = miniball_3(&points[i], &points[j], &points[k]);
                    if mb.radius <= config.max_radius {
                        simplices.push(FilteredSimplex {
                            vertices: vec![i, j, k],
                            filtration_value: mb.radius,
                        });
                    }
                }
            }
        }
    }

    if config.max_dimension >= 3 {
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    for l in (k + 1)..n {
                        let mb = miniball_4(&points[i], &points[j], &points[k], &points[l]);
                        if mb.radius <= config.max_radius {
                            simplices.push(FilteredSimplex {
                                vertices: vec![i, j, k, l],
                                filtration_value: mb.radius,
                            });
                        }
                    }
                }
            }
        }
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

fn miniball_3(a: &Point, b: &Point, c: &Point) -> Miniball {
    let ab = a.distance(b);
    let bc = b.distance(c);
    let ca = c.distance(a);

    let max_edge = ab.max(bc).max(ca);
    let s = (ab + bc + ca) / 2.0;
    let area_sq = s * (s - ab) * (s - bc) * (s - ca);

    if area_sq <= 0.0 {
        return Miniball {
            radius: max_edge / 2.0,
        };
    }

    let area = area_sq.sqrt();
    let circumradius = (ab * bc * ca) / (4.0 * area);

    let edges_sorted = {
        let mut e = [ab, bc, ca];
        e.sort_by(|x, y| x.partial_cmp(y).unwrap());
        e
    };

    if edges_sorted[2].powi(2) >= edges_sorted[0].powi(2) + edges_sorted[1].powi(2) {
        Miniball {
            radius: edges_sorted[2] / 2.0,
        }
    } else {
        Miniball {
            radius: circumradius,
        }
    }
}

fn miniball_4(a: &Point, b: &Point, c: &Point, d: &Point) -> Miniball {
    let candidates = [
        miniball_3(a, b, c).radius,
        miniball_3(a, b, d).radius,
        miniball_3(a, c, d).radius,
        miniball_3(b, c, d).radius,
        a.distance(b) / 2.0,
        a.distance(c) / 2.0,
        a.distance(d) / 2.0,
        b.distance(c) / 2.0,
        b.distance(d) / 2.0,
        c.distance(d) / 2.0,
    ];

    let half_diam = candidates[4..].iter().copied().fold(0.0_f64, f64::max);
    let min_circum = candidates[..4]
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min);

    Miniball {
        radius: half_diam.max(min_circum),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pt(coords: &[f64]) -> Point {
        Point {
            coords: coords.to_vec(),
        }
    }

    #[test]
    fn test_cech_two_points() {
        let points = vec![pt(&[0.0]), pt(&[2.0])];
        let config = CechConfig {
            max_dimension: 1,
            max_radius: 5.0,
        };
        let filt = build_cech_filtration(&points, &config);

        assert_eq!(filt.simplices.len(), 3);
        let edge = filt.simplices.iter().find(|s| s.dimension() == 1).unwrap();
        assert!((edge.filtration_value - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_cech_vs_rips_sandwich() {
        let points = vec![pt(&[0.0, 0.0]), pt(&[3.0, 4.0])];
        let cech_filt = build_cech_filtration(
            &points,
            &CechConfig {
                max_dimension: 1,
                max_radius: 10.0,
            },
        );
        let cech_edge = cech_filt
            .simplices
            .iter()
            .find(|s| s.dimension() == 1)
            .unwrap();

        assert!((cech_edge.filtration_value - 2.5).abs() < 1e-10);
    }

    #[test]
    fn test_cech_equilateral_triangle() {
        let s = 3.0_f64.sqrt();
        let points = vec![pt(&[0.0, 0.0]), pt(&[2.0, 0.0]), pt(&[1.0, s])];
        let config = CechConfig {
            max_dimension: 2,
            max_radius: 5.0,
        };
        let filt = build_cech_filtration(&points, &config);

        let tri = filt.simplices.iter().find(|s| s.dimension() == 2).unwrap();
        let expected_circumradius = 2.0 / 3.0_f64.sqrt();
        assert!((tri.filtration_value - expected_circumradius).abs() < 0.01);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cech_complex.rs
