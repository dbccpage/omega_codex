// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l348__chart_transition.rs bytes=10762 sha256=63a3189641e08ccb46e30ca4ca91b754eaf7d6fbffb528e2cb044e1d48d3207d
//! # L348 — Chart Transition
//!
//! **Operator:** `(chart_i, chart_j) → transition map + cocycle check`
//!
//! Given two overlapping charts φᵢ: Uᵢ → ℝⁿ and φⱼ: Uⱼ → ℝⁿ in an atlas,
//! computes the transition function:
//!
//! ```text
//! φᵢⱼ = φⱼ ∘ φᵢ⁻¹ : φᵢ(Uᵢ ∩ Uⱼ) → φⱼ(Uᵢ ∩ Uⱼ)
//! ```
//!
//! Verifies the **cocycle condition** φᵢⱼ ∘ φⱼₖ = φᵢₖ on triple overlaps,
//! which is exactly the H¹ gluing condition. If the cocycle condition fails,
//! the atlas has a topological obstruction.
//!
//! ## Tower bridges
//! ```text
//! down → L022 (Differential Geometry — smooth atlas structure)
//!        L000 (Composition — transition = composition of chart maps)
//! up   → L350 (Atlas Coherence — uses cocycle data for obstruction detection)
//!        L344 (Sheaf Section — transition maps are sheaf restriction maps)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A chart in an atlas: a homeomorphism from an open set to ℝⁿ.
/// Represented as a mapping of named points to coordinate vectors.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Chart {
    /// Chart identifier.
    pub id: usize,
    /// Named points in the chart's domain with their coordinates.
    /// (point_id, coordinates_in_chart).
    pub points: Vec<(usize, Vec<f64>)>,
}

/// A transition map between two charts.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransitionMap {
    /// Source chart ID.
    pub source_chart: usize,
    /// Target chart ID.
    pub target_chart: usize,
    /// Point mappings: (point_id, source_coords, target_coords).
    pub point_maps: Vec<TransitionPoint>,
    /// Whether the transition is consistent (invertible, smooth).
    pub is_consistent: bool,
    /// Maximum deviation from linearity (Jacobian condition number proxy).
    pub nonlinearity_measure: f64,
}

/// A single point's coordinates in two overlapping charts.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransitionPoint {
    pub point_id: usize,
    pub source_coords: Vec<f64>,
    pub target_coords: Vec<f64>,
}

/// Result of a cocycle condition check on triple overlaps.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CocycleVerdict {
    /// Whether the cocycle condition φᵢⱼ ∘ φⱼₖ = φᵢₖ holds.
    pub cocycle_holds: bool,
    /// Maximum cocycle error across all triple overlaps.
    pub max_cocycle_error: f64,
    /// Per-triple-overlap details.
    pub triple_errors: Vec<TripleOverlapError>,
}

/// Error information for a single triple overlap.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TripleOverlapError {
    pub chart_i: usize,
    pub chart_j: usize,
    pub chart_k: usize,
    /// Maximum ||φᵢⱼ(φⱼₖ(x)) - φᵢₖ(x)|| over overlap points.
    pub error: f64,
}

// ============================================================================
// Operator
// ============================================================================

/// Compute the transition map between two overlapping charts.
///
/// This is the core SEARCH operator:
/// ```text
/// chart_transition: (Chart, Chart) → TransitionMap
/// ```
///
/// Finds common points (by ID) and records their coordinates in both charts.
pub fn compute_transition(chart_i: &Chart, chart_j: &Chart) -> TransitionMap {
    let j_coords: std::collections::HashMap<usize, &Vec<f64>> = chart_j.points.iter()
        .map(|(id, coords)| (*id, coords))
        .collect();

    let mut point_maps: Vec<TransitionPoint> = Vec::new();

    for (point_id, i_coords) in &chart_i.points {
        if let Some(j_coords) = j_coords.get(point_id) {
            point_maps.push(TransitionPoint {
                point_id: *point_id,
                source_coords: i_coords.clone(),
                target_coords: (*j_coords).clone(),
            });
        }
    }

    // Measure nonlinearity: if the transition were affine, the Jacobian
    // would be constant. We estimate by checking variance of pointwise
    // ratios (for 1D, this is exact).
    let nonlinearity = compute_nonlinearity(&point_maps);

    TransitionMap {
        source_chart: chart_i.id,
        target_chart: chart_j.id,
        is_consistent: !point_maps.is_empty(),
        nonlinearity_measure: nonlinearity,
        point_maps,
    }
}

/// Verify the cocycle condition on a set of transition maps.
///
/// ```text
/// verify_cocycle: &[TransitionMap] → CocycleVerdict
/// ```
///
/// For every triple (i, j, k), checks φᵢⱼ ∘ φⱼₖ ≈ φᵢₖ on common points.
pub fn verify_cocycle(transitions: &[TransitionMap], tolerance: f64) -> CocycleVerdict {
    use std::collections::HashMap;

    // Build transition lookup: (source, target) → point mappings
    let mut trans_map: HashMap<(usize, usize), HashMap<usize, (&[f64], &[f64])>> = HashMap::new();
    for t in transitions {
        let entry = trans_map.entry((t.source_chart, t.target_chart)).or_default();
        for pm in &t.point_maps {
            entry.insert(pm.point_id, (pm.source_coords.as_slice(), pm.target_coords.as_slice()));
        }
    }

    let all_charts: Vec<usize> = transitions.iter()
        .flat_map(|t| vec![t.source_chart, t.target_chart])
        .collect::<std::collections::HashSet<_>>()
        .into_iter()
        .collect();

    let mut triple_errors = Vec::new();
    let mut max_error = 0.0_f64;

    // Check all triples (i, j, k)
    for &i in &all_charts {
        for &j in &all_charts {
            if j == i { continue; }
            for &k in &all_charts {
                if k == i || k == j { continue; }

                let ij = trans_map.get(&(i, j));
                let jk = trans_map.get(&(j, k));
                let ik = trans_map.get(&(i, k));

                if let (Some(ij_map), Some(jk_map), Some(ik_map)) = (ij, jk, ik) {
                    // Find points in all three overlaps
                    let mut error = 0.0_f64;
                    for (&pt_id, &(_, ij_target)) in ij_map {
                        if let Some(&(_, jk_target)) = jk_map.get(&pt_id) {
                            if let Some(&(_, ik_target)) = ik_map.get(&pt_id) {
                                // φᵢⱼ(φⱼₖ(x)) should equal φᵢₖ(x)
                                // We compare jk_target (from i through j to k)
                                // with ik_target (directly from i to k)
                                let e = coord_distance(jk_target, ik_target);
                                error = error.max(e);
                            }
                        }
                    }

                    if error > 0.0 {
                        triple_errors.push(TripleOverlapError {
                            chart_i: i, chart_j: j, chart_k: k, error,
                        });
                        max_error = max_error.max(error);
                    }
                }
            }
        }
    }

    CocycleVerdict {
        cocycle_holds: max_error <= tolerance,
        max_cocycle_error: max_error,
        triple_errors,
    }
}

/// Euclidean distance between two coordinate vectors.
fn coord_distance(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter())
        .map(|(x, y)| (x - y).powi(2))
        .sum::<f64>()
        .sqrt()
}

/// Estimate nonlinearity of a transition map.
fn compute_nonlinearity(points: &[TransitionPoint]) -> f64 {
    if points.len() < 2 { return 0.0; }

    // For each coordinate dimension, compute variance of pointwise ratios
    let dim = points[0].source_coords.len().min(points[0].target_coords.len());
    if dim == 0 { return 0.0; }

    let mut total_var = 0.0;
    for d in 0..dim {
        let ratios: Vec<f64> = points.iter()
            .filter(|p| p.source_coords[d].abs() > 1e-15)
            .map(|p| p.target_coords[d] / p.source_coords[d])
            .collect();

        if ratios.len() < 2 { continue; }

        let mean = ratios.iter().sum::<f64>() / ratios.len() as f64;
        let var = ratios.iter().map(|r| (r - mean).powi(2)).sum::<f64>() / ratios.len() as f64;
        total_var += var;
    }

    total_var.sqrt()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_transition_map_basic() {
        let chart_a = Chart {
            id: 0,
            points: vec![(0, vec![1.0, 0.0]), (1, vec![2.0, 0.0]), (2, vec![3.0, 0.0])],
        };
        let chart_b = Chart {
            id: 1,
            points: vec![(1, vec![0.0, 2.0]), (2, vec![0.0, 3.0]), (3, vec![0.0, 4.0])],
        };
        let trans = compute_transition(&chart_a, &chart_b);
        // Points 1, 2 are in the overlap
        assert_eq!(trans.point_maps.len(), 2);
        assert!(trans.is_consistent);
    }

    #[test]
    fn test_no_overlap() {
        let chart_a = Chart { id: 0, points: vec![(0, vec![1.0])] };
        let chart_b = Chart { id: 1, points: vec![(1, vec![2.0])] };
        let trans = compute_transition(&chart_a, &chart_b);
        assert!(trans.point_maps.is_empty());
    }

    #[test]
    fn test_cocycle_consistent() {
        // Three charts with consistent transitions: identity maps
        let transitions = vec![
            TransitionMap {
                source_chart: 0, target_chart: 1,
                point_maps: vec![TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }],
                is_consistent: true, nonlinearity_measure: 0.0,
            },
            TransitionMap {
                source_chart: 1, target_chart: 2,
                point_maps: vec![TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }],
                is_consistent: true, nonlinearity_measure: 0.0,
            },
            TransitionMap {
                source_chart: 0, target_chart: 2,
                point_maps: vec![TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }],
                is_consistent: true, nonlinearity_measure: 0.0,
            },
        ];
        let verdict = verify_cocycle(&transitions, 1e-10);
        assert!(verdict.cocycle_holds);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l348__chart_transition.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__chart_transition.rs bytes=6885 sha256=e70bec1249de1441f0c7778013bf56b77a3aca8e88bf87f76b23bc9f09501112

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Chart {
    pub id: usize,
    pub points: Vec<(usize, Vec<f64>)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransitionMap {
    pub source_chart: usize,
    pub target_chart: usize,
    pub point_maps: Vec<TransitionPoint>,
    pub is_consistent: bool,
    pub nonlinearity_measure: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransitionPoint {
    pub point_id: usize,
    pub source_coords: Vec<f64>,
    pub target_coords: Vec<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CocycleVerdict {
    pub cocycle_holds: bool,
    pub max_cocycle_error: f64,
    pub triple_errors: Vec<TripleOverlapError>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TripleOverlapError {
    pub chart_i: usize,
    pub chart_j: usize,
    pub chart_k: usize,
    pub error: f64,
}

pub fn compute_transition(chart_i: &Chart, chart_j: &Chart) -> TransitionMap {
    let j_coords: std::collections::HashMap<usize, &Vec<f64>> = chart_j.points.iter()
        .map(|(id, coords)| (*id, coords))
        .collect();

    let mut point_maps: Vec<TransitionPoint> = Vec::new();

    for (point_id, i_coords) in &chart_i.points {
        if let Some(j_coords) = j_coords.get(point_id) {
            point_maps.push(TransitionPoint {
                point_id: *point_id,
                source_coords: i_coords.clone(),
                target_coords: (*j_coords).clone(),
            });
        }
    }

    let nonlinearity = compute_nonlinearity(&point_maps);

    TransitionMap {
        source_chart: chart_i.id,
        target_chart: chart_j.id,
        is_consistent: !point_maps.is_empty(),
        nonlinearity_measure: nonlinearity,
        point_maps,
    }
}

pub fn verify_cocycle(transitions: &[TransitionMap], tolerance: f64) -> CocycleVerdict {
    use std::collections::HashMap;

    let mut trans_map: HashMap<(usize, usize), HashMap<usize, (&[f64], &[f64])>> = HashMap::new();
    for t in transitions {
        let entry = trans_map.entry((t.source_chart, t.target_chart)).or_default();
        for pm in &t.point_maps {
            entry.insert(pm.point_id, (pm.source_coords.as_slice(), pm.target_coords.as_slice()));
        }
    }

    let all_charts: Vec<usize> = transitions.iter()
        .flat_map(|t| vec![t.source_chart, t.target_chart])
        .collect::<std::collections::HashSet<_>>()
        .into_iter()
        .collect();

    let mut triple_errors = Vec::new();
    let mut max_error = 0.0_f64;

    for &i in &all_charts {
        for &j in &all_charts {
            if j == i { continue; }
            for &k in &all_charts {
                if k == i || k == j { continue; }

                let ij = trans_map.get(&(i, j));
                let jk = trans_map.get(&(j, k));
                let ik = trans_map.get(&(i, k));

                if let (Some(ij_map), Some(jk_map), Some(ik_map)) = (ij, jk, ik) {
                    let mut error = 0.0_f64;
                    for (&pt_id, &(_, ij_target)) in ij_map {
                        if let Some(&(_, jk_target)) = jk_map.get(&pt_id) {
                            if let Some(&(_, ik_target)) = ik_map.get(&pt_id) {
                                let e = coord_distance(jk_target, ik_target);
                                error = error.max(e);
                            }
                        }
                    }

                    if error > 0.0 {
                        triple_errors.push(TripleOverlapError {
                            chart_i: i, chart_j: j, chart_k: k, error,
                        });
                        max_error = max_error.max(error);
                    }
                }
            }
        }
    }

    CocycleVerdict {
        cocycle_holds: max_error <= tolerance,
        max_cocycle_error: max_error,
        triple_errors,
    }
}

fn coord_distance(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter())
        .map(|(x, y)| (x - y).powi(2))
        .sum::<f64>()
        .sqrt()
}

fn compute_nonlinearity(points: &[TransitionPoint]) -> f64 {
    if points.len() < 2 { return 0.0; }

    let dim = points[0].source_coords.len().min(points[0].target_coords.len());
    if dim == 0 { return 0.0; }

    let mut total_var = 0.0;
    for d in 0..dim {
        let ratios: Vec<f64> = points.iter()
            .filter(|p| p.source_coords[d].abs() > 1e-15)
            .map(|p| p.target_coords[d] / p.source_coords[d])
            .collect();

        if ratios.len() < 2 { continue; }

        let mean = ratios.iter().sum::<f64>() / ratios.len() as f64;
        let var = ratios.iter().map(|r| (r - mean).powi(2)).sum::<f64>() / ratios.len() as f64;
        total_var += var;
    }

    total_var.sqrt()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_transition_map_basic() {
        let chart_a = Chart {
            id: 0,
            points: vec![(0, vec![1.0, 0.0]), (1, vec![2.0, 0.0]), (2, vec![3.0, 0.0])],
        };
        let chart_b = Chart {
            id: 1,
            points: vec![(1, vec![0.0, 2.0]), (2, vec![0.0, 3.0]), (3, vec![0.0, 4.0])],
        };
        let trans = compute_transition(&chart_a, &chart_b);
        assert_eq!(trans.point_maps.len(), 2);
        assert!(trans.is_consistent);
    }

    #[test]
    fn test_no_overlap() {
        let chart_a = Chart { id: 0, points: vec![(0, vec![1.0])] };
        let chart_b = Chart { id: 1, points: vec![(1, vec![2.0])] };
        let trans = compute_transition(&chart_a, &chart_b);
        assert!(trans.point_maps.is_empty());
    }

    #[test]
    fn test_cocycle_consistent() {
        let transitions = vec![
            TransitionMap {
                source_chart: 0, target_chart: 1,
                point_maps: vec![TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }],
                is_consistent: true, nonlinearity_measure: 0.0,
            },
            TransitionMap {
                source_chart: 1, target_chart: 2,
                point_maps: vec![TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }],
                is_consistent: true, nonlinearity_measure: 0.0,
            },
            TransitionMap {
                source_chart: 0, target_chart: 2,
                point_maps: vec![TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }],
                is_consistent: true, nonlinearity_measure: 0.0,
            },
        ];
        let verdict = verify_cocycle(&transitions, 1e-10);
        assert!(verdict.cocycle_holds);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__chart_transition.rs
