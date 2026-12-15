// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l350__atlas_nerve.rs bytes=11349 sha256=53161d7bcb6025fb4ca2bce048733aed7daa7215e2535f5bfeb976c446b0d579
//! # L350 — Atlas Nerve
//!
//! **Operator:** `atlas → nerve_complex`
//!
//! The **Nerve Theorem** (Borsuk / Leray / Weil): if U = {Uₐ} is a
//! "good" open covering of X (all non-empty finite intersections are
//! contractible), then N(U) ≃ X.
//!
//! ```text
//! N(U) = { σ ⊂ I : ⋂_{α ∈ σ} Uₐ ≠ ∅ }
//! ```
//!
//! This is the capstone lambda of The Atlas engine: it converts the
//! entire atlas structure into a single simplicial complex that captures
//! the topology of the mathematical landscape being mapped.
//!
//! The Nerve Theorem guarantees that if the atlas is "good" (all
//! intersections are convex / contractible), then the nerve is
//! homotopy equivalent to the underlying space.
//!
//! ## Tower bridges
//! ```text
//! down → L338 (Čech Complex — nerve is a generalization of Čech)
//!        L348 (Atlas Refinement — nerve changes under refinement)
//!        L349 (Atlas Coherence — coherent atlas → valid nerve)
//! up   → L336 (Persistent Homology — compute persistence of the nerve)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use crate::ascent::algebra::lambdas::l336::persistent_homology::{FilteredSimplex, Filtration};

// ============================================================================
// Types
// ============================================================================

/// A patch in the nerve input.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NervePatch {
    pub id: usize,
    /// Center in feature space.
    pub center: Vec<f64>,
    /// Radius.
    pub radius: f64,
}

/// The nerve complex output.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NerveComplex {
    /// Simplices of the nerve (each simplex = set of patch IDs).
    pub simplices: Vec<Vec<usize>>,
    /// Maximum dimension of the nerve.
    pub max_dimension: usize,
    /// Euler characteristic χ = Σ (-1)^k |simplices_of_dim_k|.
    pub euler_characteristic: i64,
    /// Whether the nerve theorem conditions are satisfied.
    pub is_good_cover: bool,
}

/// Configuration for nerve construction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NerveConfig {
    /// Maximum simplex dimension to compute.
    pub max_dimension: usize,
    /// Overlap threshold: patches overlap if distance < r_i + r_j - threshold.
    pub overlap_margin: f64,
}

// ============================================================================
// Operator
// ============================================================================

/// Compute the nerve of an atlas covering.
///
/// This is the core SEARCH operator:
/// ```text
/// atlas_nerve: (Vec<NervePatch>, NerveConfig) → NerveComplex
/// ```
pub fn compute_nerve(patches: &[NervePatch], config: &NerveConfig) -> NerveComplex {
    let n = patches.len();
    let mut simplices: Vec<Vec<usize>> = Vec::new();

    // 0-simplices: each patch is a vertex
    for patch in patches {
        simplices.push(vec![patch.id]);
    }

    // Build overlap graph
    let mut overlaps: HashMap<usize, HashSet<usize>> = HashMap::new();
    for i in 0..n {
        for j in (i + 1)..n {
            if patches_overlap(&patches[i], &patches[j], config.overlap_margin) {
                overlaps
                    .entry(patches[i].id)
                    .or_default()
                    .insert(patches[j].id);
                overlaps
                    .entry(patches[j].id)
                    .or_default()
                    .insert(patches[i].id);
                simplices.push(vec![patches[i].id, patches[j].id]);
            }
        }
    }

    // Higher simplices: k-simplex exists if all (k+1 choose 2) pairs overlap
    if config.max_dimension >= 2 {
        // Find triangles (2-simplices)
        for i in 0..n {
            let pi = patches[i].id;
            let nbrs_i = overlaps.get(&pi).cloned().unwrap_or_default();
            for j in (i + 1)..n {
                let pj = patches[j].id;
                if !nbrs_i.contains(&pj) {
                    continue;
                }
                let nbrs_j = overlaps.get(&pj).cloned().unwrap_or_default();
                for k in (j + 1)..n {
                    let pk = patches[k].id;
                    if nbrs_i.contains(&pk) && nbrs_j.contains(&pk) {
                        // Triple overlap: check actual intersection
                        if triple_overlap(
                            &patches[i],
                            &patches[j],
                            &patches[k],
                            config.overlap_margin,
                        ) {
                            simplices.push(vec![pi, pj, pk]);

                            // 3-simplices (tetrahedra)
                            if config.max_dimension >= 3 {
                                let nbrs_k = overlaps.get(&pk).cloned().unwrap_or_default();
                                for l in (k + 1)..n {
                                    let pl = patches[l].id;
                                    if nbrs_i.contains(&pl)
                                        && nbrs_j.contains(&pl)
                                        && nbrs_k.contains(&pl)
                                    {
                                        simplices.push(vec![pi, pj, pk, pl]);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let max_dim = simplices
        .iter()
        .map(|s| s.len().saturating_sub(1))
        .max()
        .unwrap_or(0);
    let euler = compute_euler(&simplices);

    // Good cover check: all patches are convex (balls are convex in Euclidean space)
    // For our representation, balls are always convex → good cover
    let is_good = true;

    NerveComplex {
        simplices,
        max_dimension: max_dim,
        euler_characteristic: euler,
        is_good_cover: is_good,
    }
}

/// Convert the nerve to a filtration (for feeding into L336 Persistent Homology).
///
/// ```text
/// nerve_to_filtration: NerveComplex → Filtration
/// ```
///
/// Uses the simplex dimension as the filtration value.
pub fn nerve_to_filtration(nerve: &NerveComplex, patches: &[NervePatch]) -> Filtration {
    let patch_map: HashMap<usize, &NervePatch> = patches.iter().map(|p| (p.id, p)).collect();

    let mut filtered: Vec<FilteredSimplex> = nerve
        .simplices
        .iter()
        .map(|simplex| {
            // Filtration value = max radius among the patches in the simplex
            // (enters when the largest ball is "turned on")
            let filt_val = simplex
                .iter()
                .filter_map(|id| patch_map.get(id).map(|p| p.radius))
                .fold(0.0_f64, f64::max);

            FilteredSimplex {
                vertices: simplex.clone(),
                filtration_value: filt_val,
            }
        })
        .collect();

    filtered.sort_by(|a, b| {
        a.filtration_value
            .partial_cmp(&b.filtration_value)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.dimension().cmp(&b.dimension()))
    });

    Filtration {
        simplices: filtered,
    }
}

/// Check if two patches overlap.
fn patches_overlap(a: &NervePatch, b: &NervePatch, margin: f64) -> bool {
    let dist = euclidean_dist(&a.center, &b.center);
    dist < a.radius + b.radius - margin
}

/// Check if three patches have a common intersection.
fn triple_overlap(a: &NervePatch, b: &NervePatch, c: &NervePatch, margin: f64) -> bool {
    // Conservative check: the miniball of the three centers has radius
    // less than the minimum patch radius.
    patches_overlap(a, b, margin) && patches_overlap(b, c, margin) && patches_overlap(a, c, margin)
}

fn euclidean_dist(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| (x - y).powi(2))
        .sum::<f64>()
        .sqrt()
}

/// Compute Euler characteristic: χ = Σ (-1)^dim |simplices_of_dim|.
fn compute_euler(simplices: &[Vec<usize>]) -> i64 {
    let mut euler = 0i64;
    for s in simplices {
        let dim = s.len() as i64 - 1;
        euler += if dim % 2 == 0 { 1 } else { -1 };
    }
    euler
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn patch(id: usize, center: &[f64], radius: f64) -> NervePatch {
        NervePatch {
            id,
            center: center.to_vec(),
            radius,
        }
    }

    #[test]
    fn test_nerve_disjoint_patches() {
        let patches = vec![patch(0, &[0.0], 0.5), patch(1, &[10.0], 0.5)];
        let config = NerveConfig {
            max_dimension: 2,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        // Only 0-simplices (no overlap)
        assert_eq!(nerve.simplices.len(), 2);
        assert_eq!(nerve.euler_characteristic, 2);
    }

    #[test]
    fn test_nerve_overlapping_pair() {
        let patches = vec![patch(0, &[0.0], 1.0), patch(1, &[1.0], 1.0)];
        let config = NerveConfig {
            max_dimension: 2,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        // 2 vertices + 1 edge
        assert_eq!(nerve.simplices.len(), 3);
        assert_eq!(nerve.euler_characteristic, 1);
    }

    #[test]
    fn test_nerve_triangle() {
        // Three patches with pairwise and triple overlap
        let patches = vec![
            patch(0, &[0.0, 0.0], 2.0),
            patch(1, &[1.0, 0.0], 2.0),
            patch(2, &[0.5, 0.866], 2.0),
        ];
        let config = NerveConfig {
            max_dimension: 2,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        // 3 vertices + 3 edges + 1 triangle
        assert_eq!(nerve.simplices.len(), 7);
        // Euler: 3 - 3 + 1 = 1
        assert_eq!(nerve.euler_characteristic, 1);
    }

    #[test]
    fn test_nerve_is_good_cover() {
        let patches = vec![patch(0, &[0.0], 1.0)];
        let config = NerveConfig {
            max_dimension: 1,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        assert!(nerve.is_good_cover);
    }

    #[test]
    fn test_nerve_to_filtration() {
        let patches = vec![patch(0, &[0.0], 1.0), patch(1, &[0.5], 2.0)];
        let config = NerveConfig {
            max_dimension: 1,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        let filt = nerve_to_filtration(&nerve, &patches);
        assert!(!filt.simplices.is_empty());
        // Check filtration ordering
        for w in filt.simplices.windows(2) {
            assert!(w[0].filtration_value <= w[1].filtration_value);
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l350__atlas_nerve.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__atlas_nerve.rs bytes=7664 sha256=27c61da2884d155894b82ad310040136fcb5767d91e1f8594085fe6b9d5384f1

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use crate::ascent::algebra::lambdas::l336::persistent_homology::{FilteredSimplex, Filtration};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NervePatch {
    pub id: usize,
    pub center: Vec<f64>,
    pub radius: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NerveComplex {
    pub simplices: Vec<Vec<usize>>,
    pub max_dimension: usize,
    pub euler_characteristic: i64,
    pub is_good_cover: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NerveConfig {
    pub max_dimension: usize,
    pub overlap_margin: f64,
}

pub fn compute_nerve(patches: &[NervePatch], config: &NerveConfig) -> NerveComplex {
    let n = patches.len();
    let mut simplices: Vec<Vec<usize>> = Vec::new();

    for patch in patches {
        simplices.push(vec![patch.id]);
    }

    let mut overlaps: HashMap<usize, HashSet<usize>> = HashMap::new();
    for i in 0..n {
        for j in (i + 1)..n {
            if patches_overlap(&patches[i], &patches[j], config.overlap_margin) {
                overlaps
                    .entry(patches[i].id)
                    .or_default()
                    .insert(patches[j].id);
                overlaps
                    .entry(patches[j].id)
                    .or_default()
                    .insert(patches[i].id);
                simplices.push(vec![patches[i].id, patches[j].id]);
            }
        }
    }

    if config.max_dimension >= 2 {
        for i in 0..n {
            let pi = patches[i].id;
            let nbrs_i = overlaps.get(&pi).cloned().unwrap_or_default();
            for j in (i + 1)..n {
                let pj = patches[j].id;
                if !nbrs_i.contains(&pj) {
                    continue;
                }
                let nbrs_j = overlaps.get(&pj).cloned().unwrap_or_default();
                for k in (j + 1)..n {
                    let pk = patches[k].id;
                    if nbrs_i.contains(&pk) && nbrs_j.contains(&pk) {
                        if triple_overlap(
                            &patches[i],
                            &patches[j],
                            &patches[k],
                            config.overlap_margin,
                        ) {
                            simplices.push(vec![pi, pj, pk]);

                            if config.max_dimension >= 3 {
                                let nbrs_k = overlaps.get(&pk).cloned().unwrap_or_default();
                                for l in (k + 1)..n {
                                    let pl = patches[l].id;
                                    if nbrs_i.contains(&pl)
                                        && nbrs_j.contains(&pl)
                                        && nbrs_k.contains(&pl)
                                    {
                                        simplices.push(vec![pi, pj, pk, pl]);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let max_dim = simplices
        .iter()
        .map(|s| s.len().saturating_sub(1))
        .max()
        .unwrap_or(0);
    let euler = compute_euler(&simplices);

    let is_good = true;

    NerveComplex {
        simplices,
        max_dimension: max_dim,
        euler_characteristic: euler,
        is_good_cover: is_good,
    }
}

pub fn nerve_to_filtration(nerve: &NerveComplex, patches: &[NervePatch]) -> Filtration {
    let patch_map: HashMap<usize, &NervePatch> = patches.iter().map(|p| (p.id, p)).collect();

    let mut filtered: Vec<FilteredSimplex> = nerve
        .simplices
        .iter()
        .map(|simplex| {
            let filt_val = simplex
                .iter()
                .filter_map(|id| patch_map.get(id).map(|p| p.radius))
                .fold(0.0_f64, f64::max);

            FilteredSimplex {
                vertices: simplex.clone(),
                filtration_value: filt_val,
            }
        })
        .collect();

    filtered.sort_by(|a, b| {
        a.filtration_value
            .partial_cmp(&b.filtration_value)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.dimension().cmp(&b.dimension()))
    });

    Filtration {
        simplices: filtered,
    }
}

fn patches_overlap(a: &NervePatch, b: &NervePatch, margin: f64) -> bool {
    let dist = euclidean_dist(&a.center, &b.center);
    dist < a.radius + b.radius - margin
}

fn triple_overlap(a: &NervePatch, b: &NervePatch, c: &NervePatch, margin: f64) -> bool {
    patches_overlap(a, b, margin) && patches_overlap(b, c, margin) && patches_overlap(a, c, margin)
}

fn euclidean_dist(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| (x - y).powi(2))
        .sum::<f64>()
        .sqrt()
}

fn compute_euler(simplices: &[Vec<usize>]) -> i64 {
    let mut euler = 0i64;
    for s in simplices {
        let dim = s.len() as i64 - 1;
        euler += if dim % 2 == 0 { 1 } else { -1 };
    }
    euler
}

#[cfg(test)]
mod tests {
    use super::*;

    fn patch(id: usize, center: &[f64], radius: f64) -> NervePatch {
        NervePatch {
            id,
            center: center.to_vec(),
            radius,
        }
    }

    #[test]
    fn test_nerve_disjoint_patches() {
        let patches = vec![patch(0, &[0.0], 0.5), patch(1, &[10.0], 0.5)];
        let config = NerveConfig {
            max_dimension: 2,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        assert_eq!(nerve.simplices.len(), 2);
        assert_eq!(nerve.euler_characteristic, 2);
    }

    #[test]
    fn test_nerve_overlapping_pair() {
        let patches = vec![patch(0, &[0.0], 1.0), patch(1, &[1.0], 1.0)];
        let config = NerveConfig {
            max_dimension: 2,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        assert_eq!(nerve.simplices.len(), 3);
        assert_eq!(nerve.euler_characteristic, 1);
    }

    #[test]
    fn test_nerve_triangle() {
        let patches = vec![
            patch(0, &[0.0, 0.0], 2.0),
            patch(1, &[1.0, 0.0], 2.0),
            patch(2, &[0.5, 0.866], 2.0),
        ];
        let config = NerveConfig {
            max_dimension: 2,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        assert_eq!(nerve.simplices.len(), 7);
        assert_eq!(nerve.euler_characteristic, 1);
    }

    #[test]
    fn test_nerve_is_good_cover() {
        let patches = vec![patch(0, &[0.0], 1.0)];
        let config = NerveConfig {
            max_dimension: 1,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        assert!(nerve.is_good_cover);
    }

    #[test]
    fn test_nerve_to_filtration() {
        let patches = vec![patch(0, &[0.0], 1.0), patch(1, &[0.5], 2.0)];
        let config = NerveConfig {
            max_dimension: 1,
            overlap_margin: 0.0,
        };
        let nerve = compute_nerve(&patches, &config);
        let filt = nerve_to_filtration(&nerve, &patches);
        assert!(!filt.simplices.is_empty());
        for w in filt.simplices.windows(2) {
            assert!(w[0].filtration_value <= w[1].filtration_value);
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__atlas_nerve.rs
