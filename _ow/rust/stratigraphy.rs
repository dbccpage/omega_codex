// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__stratigraphy.rs bytes=8478 sha256=3bcc0eee7c9fcaa7ba5847d50a577bb1eaa176ab619d63e5cfebe87fe116b567
//! Stratigraphy and basin geometry
//!
//! Problem 23: Regge Calculus for Sedimentary Basin Curvature
//! Problem 24: Stratigraphic Correlation via Sheaf Section Matching

use std::f64::consts::PI;

/// A triangulated basin surface element with edge lengths.
#[derive(Debug, Clone)]
pub struct ReggeTriangle {
    pub vertices: [usize; 3],
    pub edge_lengths: [f64; 3],
}

/// Deficit angle at a vertex (Regge curvature).
#[derive(Debug, Clone)]
pub struct ReggeDeficit {
    pub vertex: usize,
    pub deficit_angle_rad: f64,
}

/// A well-log measurement at a specific depth.
#[derive(Debug, Clone)]
pub struct WellLogEntry {
    pub depth: f64,
    pub gamma_ray: f64,
    pub resistivity: f64,
}

/// A well-log (a local section of the stratigraphic sheaf).
#[derive(Debug, Clone)]
pub struct WellLog {
    pub well_id: usize,
    pub entries: Vec<WellLogEntry>,
}

/// Correlation result between two wells at matched depths.
#[derive(Debug, Clone)]
pub struct StratigraphicCorrelation {
    pub well_a: usize,
    pub well_b: usize,
    pub cosine_similarity: f64,
    pub is_compatible: bool,
}

// ============================================================================
// Problem 23: Regge Calculus for Sedimentary Basin Curvature
// ============================================================================

/// Compute the interior angle of a triangle at a given vertex position (0, 1, 2).
///
/// Using the law of cosines: angle at vertex i opposite side a_i,
/// with adjacent sides b, c: cos(A) = (b^2 + c^2 - a^2) / (2bc).
fn triangle_angle_at(edge_lengths: &[f64; 3], vertex_pos: usize) -> f64 {
    let (opp, adj1, adj2) = match vertex_pos {
        0 => (edge_lengths[1], edge_lengths[0], edge_lengths[2]),
        1 => (edge_lengths[2], edge_lengths[0], edge_lengths[1]),
        _ => (edge_lengths[0], edge_lengths[1], edge_lengths[2]),
    };
    let cos_angle = (adj1 * adj1 + adj2 * adj2 - opp * opp) / (2.0 * adj1 * adj2);
    cos_angle.clamp(-1.0, 1.0).acos()
}

/// Compute deficit angles at all vertices of a triangulated basin surface.
///
/// ```text
/// regge_curvature: &[ReggeTriangle] -> Vec<ReggeDeficit>
/// ```
///
/// Deficit = 2pi - Sum(angles around vertex). Positive deficit = positive
/// curvature (bowl). Negative deficit = negative curvature (saddle).
/// Zero total deficit over a closed surface = Gauss-Bonnet theorem.
pub fn regge_curvature(triangles: &[ReggeTriangle]) -> Vec<ReggeDeficit> {
    // Collect all (vertex, angle) pairs from every triangle
    let angle_contributions: Vec<(usize, f64)> = triangles
        .iter()
        .flat_map(|t| (0..3).map(move |i| (t.vertices[i], triangle_angle_at(&t.edge_lengths, i))))
        .collect();

    // Group by vertex and compute deficit
    let mut vertex_angles: std::collections::BTreeMap<usize, f64> =
        std::collections::BTreeMap::new();
    angle_contributions.iter().for_each(|&(v, a)| {
        *vertex_angles.entry(v).or_insert(0.0) += a;
    });

    vertex_angles
        .iter()
        .map(|(&vertex, &total_angle)| ReggeDeficit {
            vertex,
            deficit_angle_rad: 2.0 * PI - total_angle,
        })
        .collect()
}

/// Total scalar curvature of the basin (should equal 2pi chi by Gauss-Bonnet).
pub fn total_regge_curvature(deficits: &[ReggeDeficit]) -> f64 {
    deficits.iter().map(|d| d.deficit_angle_rad).sum()
}

// ============================================================================
// Problem 24: Stratigraphic Correlation via Sheaf Section Matching
// ============================================================================

/// Compute the cosine similarity between two well-log feature vectors.
///
/// Each well-log is a local section of the stratigraphic sheaf F
/// over the spatial site. The sheaf gluing condition requires that
/// overlapping sections (wells in the same formation) must agree
/// on their restriction to the overlap. Cosine similarity > threshold
/// approx sheaf compatibility (sections glue).
fn well_log_feature_vector(log: &WellLog) -> Vec<f64> {
    log.entries
        .iter()
        .flat_map(|e| [e.gamma_ray, e.resistivity])
        .collect()
}

/// Compute cosine similarity between two vectors.
fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    let dot: f64 = a.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
    let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
    let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();
    match norm_a * norm_b > 1e-12 {
        true => dot / (norm_a * norm_b),
        false => 0.0,
    }
}

/// Stratigraphic correlation: check if two well-log sections glue
/// into the global sheaf (same formation).
///
/// ```text
/// correlate_wells: (&WellLog, &WellLog, f64) -> StratigraphicCorrelation
/// ```
///
/// The threshold is the minimum cosine similarity for sheaf compatibility.
pub fn correlate_wells(
    log_a: &WellLog,
    log_b: &WellLog,
    compatibility_threshold: f64,
) -> StratigraphicCorrelation {
    let va = well_log_feature_vector(log_a);
    let vb = well_log_feature_vector(log_b);
    let sim = cosine_similarity(&va, &vb);

    StratigraphicCorrelation {
        well_a: log_a.well_id,
        well_b: log_b.well_id,
        cosine_similarity: sim,
        is_compatible: sim >= compatibility_threshold,
    }
}

/// Batch correlation: check all well-pair sheaf compatibilities.
///
/// ```text
/// correlate_all: (&[WellLog], f64) -> Vec<StratigraphicCorrelation>
/// ```
pub fn correlate_all(logs: &[WellLog], threshold: f64) -> Vec<StratigraphicCorrelation> {
    logs.iter()
        .enumerate()
        .flat_map(|(i, a)| {
            logs.iter()
                .skip(i + 1)
                .map(move |b| correlate_wells(a, b, threshold))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_regge_curvature_flat_triangle() {
        // Single equilateral triangle - each angle is pi/3
        let triangles = vec![ReggeTriangle {
            vertices: [0, 1, 2],
            edge_lengths: [1.0, 1.0, 1.0],
        }];
        let deficits = regge_curvature(&triangles);
        // Each vertex has one angle of pi/3, deficit = 2pi - pi/3
        assert_eq!(deficits.len(), 3);
        for d in &deficits {
            assert!((d.deficit_angle_rad - (2.0 * PI - PI / 3.0)).abs() < 1e-10);
        }
    }

    #[test]
    fn test_correlate_wells_similar() {
        let log_a = WellLog {
            well_id: 1,
            entries: vec![
                WellLogEntry {
                    depth: 100.0,
                    gamma_ray: 50.0,
                    resistivity: 10.0,
                },
                WellLogEntry {
                    depth: 110.0,
                    gamma_ray: 55.0,
                    resistivity: 12.0,
                },
            ],
        };
        let log_b = WellLog {
            well_id: 2,
            entries: vec![
                WellLogEntry {
                    depth: 100.0,
                    gamma_ray: 52.0,
                    resistivity: 11.0,
                },
                WellLogEntry {
                    depth: 110.0,
                    gamma_ray: 57.0,
                    resistivity: 13.0,
                },
            ],
        };
        let corr = correlate_wells(&log_a, &log_b, 0.9);
        assert!(
            corr.cosine_similarity > 0.99,
            "Similar logs should have high similarity"
        );
        assert!(corr.is_compatible);
    }

    #[test]
    fn test_correlate_wells_dissimilar() {
        let log_a = WellLog {
            well_id: 1,
            entries: vec![WellLogEntry {
                depth: 100.0,
                gamma_ray: 100.0,
                resistivity: 1.0,
            }],
        };
        let log_b = WellLog {
            well_id: 2,
            entries: vec![WellLogEntry {
                depth: 100.0,
                gamma_ray: 1.0,
                resistivity: 100.0,
            }],
        };
        let corr = correlate_wells(&log_a, &log_b, 0.9);
        assert!(
            corr.cosine_similarity < 0.5,
            "Orthogonal logs should have low similarity"
        );
        assert!(!corr.is_compatible);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__stratigraphy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stratigraphy.rs bytes=5716 sha256=dd40fa0314a128157123dc9a33397ac3c5d5562f377f649f0d849b886fe6703a

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct ReggeTriangle {
    pub vertices: [usize; 3],
    pub edge_lengths: [f64; 3],
}

#[derive(Debug, Clone)]
pub struct ReggeDeficit {
    pub vertex: usize,
    pub deficit_angle_rad: f64,
}

#[derive(Debug, Clone)]
pub struct WellLogEntry {
    pub depth: f64,
    pub gamma_ray: f64,
    pub resistivity: f64,
}

#[derive(Debug, Clone)]
pub struct WellLog {
    pub well_id: usize,
    pub entries: Vec<WellLogEntry>,
}

#[derive(Debug, Clone)]
pub struct StratigraphicCorrelation {
    pub well_a: usize,
    pub well_b: usize,
    pub cosine_similarity: f64,
    pub is_compatible: bool,
}

fn triangle_angle_at(edge_lengths: &[f64; 3], vertex_pos: usize) -> f64 {
    let (opp, adj1, adj2) = match vertex_pos {
        0 => (edge_lengths[1], edge_lengths[0], edge_lengths[2]),
        1 => (edge_lengths[2], edge_lengths[0], edge_lengths[1]),
        _ => (edge_lengths[0], edge_lengths[1], edge_lengths[2]),
    };
    let cos_angle = (adj1 * adj1 + adj2 * adj2 - opp * opp) / (2.0 * adj1 * adj2);
    cos_angle.clamp(-1.0, 1.0).acos()
}

pub fn regge_curvature(triangles: &[ReggeTriangle]) -> Vec<ReggeDeficit> {
    let angle_contributions: Vec<(usize, f64)> = triangles
        .iter()
        .flat_map(|t| (0..3).map(move |i| (t.vertices[i], triangle_angle_at(&t.edge_lengths, i))))
        .collect();

    let mut vertex_angles: std::collections::BTreeMap<usize, f64> =
        std::collections::BTreeMap::new();
    angle_contributions.iter().for_each(|&(v, a)| {
        *vertex_angles.entry(v).or_insert(0.0) += a;
    });

    vertex_angles
        .iter()
        .map(|(&vertex, &total_angle)| ReggeDeficit {
            vertex,
            deficit_angle_rad: 2.0 * PI - total_angle,
        })
        .collect()
}

pub fn total_regge_curvature(deficits: &[ReggeDeficit]) -> f64 {
    deficits.iter().map(|d| d.deficit_angle_rad).sum()
}

fn well_log_feature_vector(log: &WellLog) -> Vec<f64> {
    log.entries
        .iter()
        .flat_map(|e| [e.gamma_ray, e.resistivity])
        .collect()
}

fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    let dot: f64 = a.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
    let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
    let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();
    match norm_a * norm_b > 1e-12 {
        true => dot / (norm_a * norm_b),
        false => 0.0,
    }
}

pub fn correlate_wells(
    log_a: &WellLog,
    log_b: &WellLog,
    compatibility_threshold: f64,
) -> StratigraphicCorrelation {
    let va = well_log_feature_vector(log_a);
    let vb = well_log_feature_vector(log_b);
    let sim = cosine_similarity(&va, &vb);

    StratigraphicCorrelation {
        well_a: log_a.well_id,
        well_b: log_b.well_id,
        cosine_similarity: sim,
        is_compatible: sim >= compatibility_threshold,
    }
}

pub fn correlate_all(logs: &[WellLog], threshold: f64) -> Vec<StratigraphicCorrelation> {
    logs.iter()
        .enumerate()
        .flat_map(|(i, a)| {
            logs.iter()
                .skip(i + 1)
                .map(move |b| correlate_wells(a, b, threshold))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_regge_curvature_flat_triangle() {
        let triangles = vec![ReggeTriangle {
            vertices: [0, 1, 2],
            edge_lengths: [1.0, 1.0, 1.0],
        }];
        let deficits = regge_curvature(&triangles);
        assert_eq!(deficits.len(), 3);
        for d in &deficits {
            assert!((d.deficit_angle_rad - (2.0 * PI - PI / 3.0)).abs() < 1e-10);
        }
    }

    #[test]
    fn test_correlate_wells_similar() {
        let log_a = WellLog {
            well_id: 1,
            entries: vec![
                WellLogEntry {
                    depth: 100.0,
                    gamma_ray: 50.0,
                    resistivity: 10.0,
                },
                WellLogEntry {
                    depth: 110.0,
                    gamma_ray: 55.0,
                    resistivity: 12.0,
                },
            ],
        };
        let log_b = WellLog {
            well_id: 2,
            entries: vec![
                WellLogEntry {
                    depth: 100.0,
                    gamma_ray: 52.0,
                    resistivity: 11.0,
                },
                WellLogEntry {
                    depth: 110.0,
                    gamma_ray: 57.0,
                    resistivity: 13.0,
                },
            ],
        };
        let corr = correlate_wells(&log_a, &log_b, 0.9);
        assert!(
            corr.cosine_similarity > 0.99,
            "Similar logs should have high similarity"
        );
        assert!(corr.is_compatible);
    }

    #[test]
    fn test_correlate_wells_dissimilar() {
        let log_a = WellLog {
            well_id: 1,
            entries: vec![WellLogEntry {
                depth: 100.0,
                gamma_ray: 100.0,
                resistivity: 1.0,
            }],
        };
        let log_b = WellLog {
            well_id: 2,
            entries: vec![WellLogEntry {
                depth: 100.0,
                gamma_ray: 1.0,
                resistivity: 100.0,
            }],
        };
        let corr = correlate_wells(&log_a, &log_b, 0.9);
        assert!(
            corr.cosine_similarity < 0.5,
            "Orthogonal logs should have low similarity"
        );
        assert!(!corr.is_compatible);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__stratigraphy.rs
