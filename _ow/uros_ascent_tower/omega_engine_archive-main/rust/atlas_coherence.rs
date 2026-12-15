// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l349__atlas_coherence.rs bytes=10673 sha256=d959a120dd85c7823c5c332b81a655d667a72fafce6e139e325a49047e802a9e
//! # L349 — Atlas Coherence
//!
//! **Operator:** `atlas → H¹_verdict`
//!
//! The coherence checker for an atlas: verifies that the gluing conditions
//! are satisfied, detecting **H¹ obstructions** (Čech cohomology classes
//! that prevent local sections from gluing globally).
//!
//! ```text
//! H¹(U, F) = ker(δ₁) / im(δ₀)
//!
//! δ₀: C⁰(U, F) → C¹(U, F)    (difference on overlaps)
//! δ₁: C¹(U, F) → C²(U, F)    (cocycle condition on triple overlaps)
//!
//! H¹ = 0     → atlas is coherent (sections glue)
//! H¹ ≠ 0     → H¹ obstruction (non-trivial cocycles prevent gluing)
//! ```
//!
//! This is the "auditor" lambda of the Atlas engine: it determines whether
//! the map-of-maps is self-consistent.
//!
//! ## Tower bridges
//! ```text
//! down → L343 (Sheaf Fusion — consistency of local models)
//!        L301 (Purity Judge — governance obstruction detection)
//!        L336 (Persistent Homology — persistent H¹ features)
//! up   → L350 (Atlas Nerve — nerve coherence)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A transition function on an overlap between two patches.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransitionFunction {
    pub patch_i: usize,
    pub patch_j: usize,
    /// The transition map data (could be a matrix, coefficients, etc.).
    pub transition_data: Vec<f64>,
}

/// Input for atlas coherence checking.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceInput {
    /// Number of patches in the atlas.
    pub num_patches: usize,
    /// Transition functions on overlaps.
    pub transitions: Vec<TransitionFunction>,
    /// Triple overlap data (for the cocycle condition).
    pub triple_overlaps: Vec<(usize, usize, usize)>,
}

/// The coherence verdict.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceVerdict {
    /// Whether the atlas is coherent (H¹ = 0).
    pub is_coherent: bool,
    /// The H¹ obstruction classes found.
    pub obstructions: Vec<Obstruction>,
    /// Total obstruction norm: ||H¹||.
    pub obstruction_norm: f64,
    /// Number of triple overlaps checked.
    pub triples_checked: usize,
    /// Number of cocycle violations found.
    pub violations: usize,
}

/// A specific H¹ obstruction (cocycle that doesn't cobound).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Obstruction {
    /// The triple overlap where the violation occurs.
    pub patches: (usize, usize, usize),
    /// The cocycle value: g_{ij} ∘ g_{jk} ∘ g_{ki} - id.
    pub cocycle_residual: f64,
    /// Severity classification.
    pub severity: ObstructionSeverity,
}

/// Severity of an obstruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionSeverity {
    /// Minor numerical error (< 1e-6).
    Negligible,
    /// Significant but possibly fixable (< 0.1).
    Repairable,
    /// Fundamental obstruction (≥ 0.1).
    Fundamental,
}

// ============================================================================
// Operator
// ============================================================================

/// Check atlas coherence by computing the Čech H¹ obstruction.
///
/// This is the core SEARCH operator:
/// ```text
/// check_coherence: CoherenceInput → CoherenceVerdict
/// ```
///
/// For each triple overlap (i, j, k), verify the cocycle condition:
/// ```text
/// g_{ij} ∘ g_{jk} ∘ g_{ki} = id
/// ```
///
/// In our representation, this means the composed transition data
/// should be close to the identity.
pub fn check_coherence(input: &CoherenceInput, tolerance: f64) -> CoherenceVerdict {
    let mut obstructions: Vec<Obstruction> = Vec::new();
    let mut max_residual = 0.0_f64;
    let mut violations = 0usize;

    // Build transition lookup: (i, j) → transition data
    let mut transition_map: std::collections::HashMap<(usize, usize), &Vec<f64>> =
        std::collections::HashMap::new();
    for t in &input.transitions {
        transition_map.insert((t.patch_i, t.patch_j), &t.transition_data);
    }

    for &(i, j, k) in &input.triple_overlaps {
        // Compose g_{ij}, g_{jk}, g_{ki}
        let g_ij = transition_map.get(&(i, j));
        let g_jk = transition_map.get(&(j, k));
        let g_ki = transition_map.get(&(k, i));

        let residual = match (g_ij, g_jk, g_ki) {
            (Some(a), Some(b), Some(c)) => cocycle_residual(a, b, c),
            _ => 0.0, // Missing transition → skip (assume identity)
        };

        max_residual = max_residual.max(residual);

        if residual > tolerance {
            violations += 1;
            let severity = if residual < 1e-6 {
                ObstructionSeverity::Negligible
            } else if residual < 0.1 {
                ObstructionSeverity::Repairable
            } else {
                ObstructionSeverity::Fundamental
            };

            obstructions.push(Obstruction {
                patches: (i, j, k),
                cocycle_residual: residual,
                severity,
            });
        }
    }

    CoherenceVerdict {
        is_coherent: violations == 0,
        obstructions,
        obstruction_norm: max_residual,
        triples_checked: input.triple_overlaps.len(),
        violations,
    }
}

/// Compute the cocycle residual: ||g_ij ∘ g_jk ∘ g_ki - id||.
///
/// For simplicity, the composition is component-wise additive (viewing
/// transitions as log-linear maps), so the cocycle condition is
/// g_ij + g_jk + g_ki ≈ 0.
fn cocycle_residual(g_ij: &[f64], g_jk: &[f64], g_ki: &[f64]) -> f64 {
    let n = g_ij.len().min(g_jk.len()).min(g_ki.len());
    let mut sum_sq = 0.0_f64;
    for idx in 0..n {
        let composed = g_ij[idx] + g_jk[idx] + g_ki[idx];
        sum_sq += composed.powi(2);
    }
    sum_sq.sqrt()
}

/// Compute the Čech H⁰ dimension (number of connected components in the nerve).
pub fn h0_dimension(input: &CoherenceInput) -> usize {
    // Union-Find on patches connected by transitions
    let n = input.num_patches;
    if n == 0 {
        return 0;
    }

    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    for t in &input.transitions {
        if t.patch_i < n && t.patch_j < n {
            let ri = find(&mut parent, t.patch_i);
            let rj = find(&mut parent, t.patch_j);
            if ri != rj {
                parent[ri] = rj;
            }
        }
    }

    let mut roots: Vec<usize> = (0..n).map(|i| find(&mut parent, i)).collect();
    roots.sort_unstable();
    roots.dedup();
    roots.len()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coherent_atlas() {
        // Triangle atlas with consistent transitions: g_01 + g_12 + g_20 = 0
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![1.0, 0.0],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![0.0, 1.0],
                },
                TransitionFunction {
                    patch_i: 2,
                    patch_j: 0,
                    transition_data: vec![-1.0, -1.0],
                },
            ],
            triple_overlaps: vec![(0, 1, 2)],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(verdict.is_coherent);
        assert_eq!(verdict.violations, 0);
    }

    #[test]
    fn test_incoherent_atlas() {
        // Transitions don't satisfy cocycle condition
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![1.0],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![1.0],
                },
                TransitionFunction {
                    patch_i: 2,
                    patch_j: 0,
                    transition_data: vec![1.0],
                },
            ],
            triple_overlaps: vec![(0, 1, 2)],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(!verdict.is_coherent);
        assert!(!verdict.obstructions.is_empty());
        // Residual = |1 + 1 + 1| = 3
        assert!((verdict.obstruction_norm - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_empty_atlas() {
        let input = CoherenceInput {
            num_patches: 0,
            transitions: vec![],
            triple_overlaps: vec![],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(verdict.is_coherent);
    }

    #[test]
    fn test_h0_connected() {
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![],
                },
            ],
            triple_overlaps: vec![],
        };
        assert_eq!(h0_dimension(&input), 1);
    }

    #[test]
    fn test_h0_disconnected() {
        let input = CoherenceInput {
            num_patches: 4,
            transitions: vec![TransitionFunction {
                patch_i: 0,
                patch_j: 1,
                transition_data: vec![],
            }],
            triple_overlaps: vec![],
        };
        assert_eq!(h0_dimension(&input), 3); // {0,1}, {2}, {3}
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l349__atlas_coherence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__atlas_coherence.rs bytes=7018 sha256=6430617db2b8de81b7f56bd6dfc8f44730fadeddd4e61a3aee9fdcfee614c483

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransitionFunction {
    pub patch_i: usize,
    pub patch_j: usize,
    pub transition_data: Vec<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceInput {
    pub num_patches: usize,
    pub transitions: Vec<TransitionFunction>,
    pub triple_overlaps: Vec<(usize, usize, usize)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceVerdict {
    pub is_coherent: bool,
    pub obstructions: Vec<Obstruction>,
    pub obstruction_norm: f64,
    pub triples_checked: usize,
    pub violations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Obstruction {
    pub patches: (usize, usize, usize),
    pub cocycle_residual: f64,
    pub severity: ObstructionSeverity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionSeverity {
    Negligible,
    Repairable,
    Fundamental,
}

pub fn check_coherence(input: &CoherenceInput, tolerance: f64) -> CoherenceVerdict {
    let mut obstructions: Vec<Obstruction> = Vec::new();
    let mut max_residual = 0.0_f64;
    let mut violations = 0usize;

    let mut transition_map: std::collections::HashMap<(usize, usize), &Vec<f64>> =
        std::collections::HashMap::new();
    for t in &input.transitions {
        transition_map.insert((t.patch_i, t.patch_j), &t.transition_data);
    }

    for &(i, j, k) in &input.triple_overlaps {
        let g_ij = transition_map.get(&(i, j));
        let g_jk = transition_map.get(&(j, k));
        let g_ki = transition_map.get(&(k, i));

        let residual = match (g_ij, g_jk, g_ki) {
            (Some(a), Some(b), Some(c)) => cocycle_residual(a, b, c),
            _ => 0.0, // Missing transition → skip (assume identity)
        };

        max_residual = max_residual.max(residual);

        if residual > tolerance {
            violations += 1;
            let severity = if residual < 1e-6 {
                ObstructionSeverity::Negligible
            } else if residual < 0.1 {
                ObstructionSeverity::Repairable
            } else {
                ObstructionSeverity::Fundamental
            };

            obstructions.push(Obstruction {
                patches: (i, j, k),
                cocycle_residual: residual,
                severity,
            });
        }
    }

    CoherenceVerdict {
        is_coherent: violations == 0,
        obstructions,
        obstruction_norm: max_residual,
        triples_checked: input.triple_overlaps.len(),
        violations,
    }
}

fn cocycle_residual(g_ij: &[f64], g_jk: &[f64], g_ki: &[f64]) -> f64 {
    let n = g_ij.len().min(g_jk.len()).min(g_ki.len());
    let mut sum_sq = 0.0_f64;
    for idx in 0..n {
        let composed = g_ij[idx] + g_jk[idx] + g_ki[idx];
        sum_sq += composed.powi(2);
    }
    sum_sq.sqrt()
}

pub fn h0_dimension(input: &CoherenceInput) -> usize {
    let n = input.num_patches;
    if n == 0 {
        return 0;
    }

    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    for t in &input.transitions {
        if t.patch_i < n && t.patch_j < n {
            let ri = find(&mut parent, t.patch_i);
            let rj = find(&mut parent, t.patch_j);
            if ri != rj {
                parent[ri] = rj;
            }
        }
    }

    let mut roots: Vec<usize> = (0..n).map(|i| find(&mut parent, i)).collect();
    roots.sort_unstable();
    roots.dedup();
    roots.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coherent_atlas() {
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![1.0, 0.0],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![0.0, 1.0],
                },
                TransitionFunction {
                    patch_i: 2,
                    patch_j: 0,
                    transition_data: vec![-1.0, -1.0],
                },
            ],
            triple_overlaps: vec![(0, 1, 2)],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(verdict.is_coherent);
        assert_eq!(verdict.violations, 0);
    }

    #[test]
    fn test_incoherent_atlas() {
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![1.0],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![1.0],
                },
                TransitionFunction {
                    patch_i: 2,
                    patch_j: 0,
                    transition_data: vec![1.0],
                },
            ],
            triple_overlaps: vec![(0, 1, 2)],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(!verdict.is_coherent);
        assert!(!verdict.obstructions.is_empty());
        assert!((verdict.obstruction_norm - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_empty_atlas() {
        let input = CoherenceInput {
            num_patches: 0,
            transitions: vec![],
            triple_overlaps: vec![],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(verdict.is_coherent);
    }

    #[test]
    fn test_h0_connected() {
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![],
                },
            ],
            triple_overlaps: vec![],
        };
        assert_eq!(h0_dimension(&input), 1);
    }

    #[test]
    fn test_h0_disconnected() {
        let input = CoherenceInput {
            num_patches: 4,
            transitions: vec![TransitionFunction {
                patch_i: 0,
                patch_j: 1,
                transition_data: vec![],
            }],
            triple_overlaps: vec![],
        };
        assert_eq!(h0_dimension(&input), 3); // {0,1}, {2}, {3}
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__atlas_coherence.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l350__atlas_coherence.rs bytes=6862 sha256=7bcbc42643852945ee798248208d97271bc80efad71c3099f534160ca8816e3d
//! # L350 — Atlas Coherence
//!
//! **Operator:** `atlas → H¹ gluing obstruction metric`
//!
//! The capstone operator of the Atlas Engine. Given an atlas of charts
//! and their transition maps, this operator evaluates the total coherence
//! of the map-space. It computes the **H¹ obstruction** — the degree to
//! which local structures fail to glue into a globally consistent whole.
//!
//! ```text
//! H¹(U, F) = ker(d₁) / im(d₀)
//! ```
//! In practice, it measures the maximum cocycle failure and the spectral
//! gap of the transition graph to determine if the atlas is trivializable,
//! meaning a single global map (ASI optimal policy) can be synthesized.
//!
//! ## Tower bridges
//! ```text
//! down → L348 (Chart Transition — provides the local gluing data)
//!        L342 (Spectral Search — provides expansion properties of the atlas)
//!        L301 (Purity Judge — checks if the atlas mixing breaks purity)
//! ```

use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l342::spectral_search::{compute_spectrum, SpectralGraph};
use crate::ascent::algebra::lambdas::l348::chart_transition::{verify_cocycle, TransitionMap};

// ============================================================================
// Types
// ============================================================================

/// An atlas represented by its transition maps.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Atlas {
    /// Number of charts in the atlas.
    pub num_charts: usize,
    /// Transition maps between overlapping charts.
    pub transitions: Vec<TransitionMap>,
}

/// The result of an atlas coherence analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceReport {
    /// Maximum failure of the cocycle condition (H¹ obstruction norm).
    pub max_cocycle_error: f64,
    /// Whether the atlas is topologically coherent (cocycle error ≈ 0).
    pub is_coherent: bool,
    /// Spectral gap of the nerve graph: measures how well-mixed the atlas is.
    pub spectral_gap: f64,
    /// Number of connected components in the atlas.
    pub connected_components: usize,
    /// Maximum nonlinearity among all transitions.
    pub max_nonlinearity: f64,
    /// Overall coherence score [0, 1] (1 = perfect global gluing).
    pub global_coherence_score: f64,
}

// ============================================================================
// Operator
// ============================================================================

/// Analyze the coherence of an atlas to detect H¹ gluing obstructions.
///
/// This is the core SEARCH operator:
/// ```text
/// check_atlas_coherence: Atlas → CoherenceReport
/// ```
///
/// Combines topological (cocycle) and spectral (Laplacian) analysis
/// to produce a unified coherence metric.
pub fn check_atlas_coherence(atlas: &Atlas, tolerance: f64) -> CoherenceReport {
    if atlas.num_charts == 0 {
        return CoherenceReport {
            max_cocycle_error: 0.0,
            is_coherent: true,
            spectral_gap: 0.0,
            connected_components: 0,
            max_nonlinearity: 0.0,
            global_coherence_score: 1.0,
        };
    }

    // 1. Topological coherence: verify cocycle condition
    let cocycle_verdict = verify_cocycle(&atlas.transitions, tolerance);

    // 2. Spectral coherence: build the nerve graph and compute spectrum
    let mut edges = Vec::new();
    let mut max_nonlin = 0.0_f64;

    for t in &atlas.transitions {
        // Edge weight: number of shared points
        let weight = t.point_maps.len() as f64;
        if weight > 0.0 {
            edges.push((t.source_chart, t.target_chart, weight));
            edges.push((t.target_chart, t.source_chart, weight)); // Undirected nerve
        }
        max_nonlin = max_nonlin.max(t.nonlinearity_measure);
    }

    let nerve_graph = SpectralGraph {
        n_vertices: atlas.num_charts,
        edges,
    };
    let spectrum = compute_spectrum(&nerve_graph);

    // 3. Synthesize global coherence score
    // - Coherent if cocycles glue perfectly
    // - Score drops exponentially with cocycle error
    // - Score drops if the atlas is disconnected
    // - High spectral gap = robust gluing

    let cocycle_penalty = (-cocycle_verdict.max_cocycle_error).exp();
    let connectivity_penalty = if spectrum.connected_components > 1 { 0.5 } else { 1.0 };
    
    // Normalize spectral gap roughly (empirical scaling based on max degree)
    // For a highly connected map-space, spectral_gap >> 0.
    let spectral_bonus = (1.0 + spectrum.spectral_gap).log10().min(1.0) * 0.1;

    let mut score = cocycle_penalty * connectivity_penalty + spectral_bonus;
    score = score.clamp(0.0, 1.0);

    CoherenceReport {
        max_cocycle_error: cocycle_verdict.max_cocycle_error,
        is_coherent: cocycle_verdict.cocycle_holds,
        spectral_gap: spectrum.spectral_gap,
        connected_components: spectrum.connected_components,
        max_nonlinearity: max_nonlin,
        global_coherence_score: score,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::l348::chart_transition::TransitionPoint;

    #[test]
    fn test_perfect_coherence() {
        // Two identical charts
        let atlas = Atlas {
            num_charts: 2,
            transitions: vec![
                TransitionMap {
                    source_chart: 0,
                    target_chart: 1,
                    point_maps: vec![
                        TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }
                    ],
                    is_consistent: true,
                    nonlinearity_measure: 0.0,
                }
            ],
        };
        let report = check_atlas_coherence(&atlas, 1e-10);
        assert!(report.is_coherent);
        assert_eq!(report.max_cocycle_error, 0.0);
        assert_eq!(report.connected_components, 1);
        assert!(report.spectral_gap > 0.0);
        assert!(report.global_coherence_score > 0.9);
    }

    #[test]
    fn test_disconnected_atlas() {
        // Two charts, no transitions
        let atlas = Atlas { num_charts: 2, transitions: vec![] };
        let report = check_atlas_coherence(&atlas, 1e-10);
        assert!(report.is_coherent); // vacuously true
        assert_eq!(report.connected_components, 2);
        assert_eq!(report.spectral_gap, 0.0);
        // Penalty for disconnection
        assert!(report.global_coherence_score <= 0.5);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l350__atlas_coherence.rs
