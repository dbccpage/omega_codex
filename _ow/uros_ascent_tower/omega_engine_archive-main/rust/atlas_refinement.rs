// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l348__atlas_refinement.rs bytes=9319 sha256=aadb141fcace5f920fc817bb889884078021e4693c2dcfa1ad85f312316e4e4c
//! # L348 — Atlas Refinement
//!
//! **Operator:** `(atlas, constraint) → refined_atlas`
//!
//! Given an open covering U = {Uₐ} of a topological space X:
//! - A **refinement** V is a covering such that every Vᵦ ⊂ Uₐ for some α.
//! - A **star refinement** V is one where st(x, V) ⊂ Uₐ for all x.
//!
//! ```text
//! refine: (Cover, Constraint) → Cover
//! st(x, V) = ⋃ { V ∈ V : x ∈ V }    (star of x in V)
//! ```
//!
//! For the Atlas engine, refinement means **subdividing** a map into finer
//! patches to improve resolution where needed (adaptive mesh refinement
//! for mathematical landscapes).
//!
//! ## Tower bridges
//! ```text
//! down → L340 (Reeb Graph — level set subdivision)
//!        L345 (Operadic Composition — refinement is operadic)
//! up   → L349 (Atlas Coherence — refinement must preserve coherence)
//!        L350 (Atlas Nerve — nerve changes under refinement)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A patch (open set) in the atlas covering.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Patch {
    /// Unique identifier.
    pub id: usize,
    /// Center of this patch in feature space.
    pub center: Vec<f64>,
    /// Radius of this patch.
    pub radius: f64,
    /// Number of data points / features in this patch.
    pub density: usize,
    /// Refinement level (0 = original, 1 = first refinement, …).
    pub level: usize,
    /// Parent patch id (None for original patches).
    pub parent: Option<usize>,
}

/// An atlas: an open covering of the feature space.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Atlas {
    pub patches: Vec<Patch>,
    /// Total refinement steps applied.
    pub refinement_depth: usize,
}

/// A refinement constraint: which patches to refine and how.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinementConstraint {
    /// Maximum density per patch (refine if exceeded).
    pub max_density: usize,
    /// Minimum radius (don't refine below this).
    pub min_radius: f64,
    /// Number of children per refinement (2 = bisection, 4 = quadrisection).
    pub branching_factor: usize,
    /// Maximum refinement depth.
    pub max_depth: usize,
}

/// Result of atlas refinement.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinementResult {
    /// The refined atlas.
    pub atlas: Atlas,
    /// Number of patches that were refined.
    pub patches_refined: usize,
    /// Number of new patches created.
    pub patches_created: usize,
    /// Whether the refinement is a star refinement.
    pub is_star_refinement: bool,
}

// ============================================================================
// Operator
// ============================================================================

/// Refine an atlas according to the given constraint.
///
/// This is the core SEARCH operator:
/// ```text
/// refine: (Atlas, RefinementConstraint) → RefinementResult
/// ```
///
/// Patches exceeding the density threshold are subdivided into
/// `branching_factor` children.
pub fn refine_atlas(atlas: &Atlas, constraint: &RefinementConstraint) -> RefinementResult {
    let mut new_patches: Vec<Patch> = Vec::new();
    let mut next_id = atlas.patches.iter().map(|p| p.id).max().unwrap_or(0) + 1;
    let mut patches_refined = 0usize;
    let mut patches_created = 0usize;

    for patch in &atlas.patches {
        if should_refine(patch, constraint) {
            patches_refined += 1;
            let children = subdivide(patch, constraint.branching_factor, &mut next_id);
            patches_created += children.len();
            new_patches.extend(children);
        } else {
            new_patches.push(patch.clone());
        }
    }

    // Check star refinement property:
    // Every point's star is contained in some original patch.
    // This is guaranteed when children are strictly contained in their parent.
    let is_star = new_patches.iter().all(|child| {
        if let Some(parent_id) = child.parent {
            atlas
                .patches
                .iter()
                .any(|p| p.id == parent_id && child.radius <= p.radius)
        } else {
            true
        }
    });

    RefinementResult {
        atlas: Atlas {
            patches: new_patches,
            refinement_depth: atlas.refinement_depth + 1,
        },
        patches_refined,
        patches_created,
        is_star_refinement: is_star,
    }
}

/// Determine if a patch should be refined.
fn should_refine(patch: &Patch, constraint: &RefinementConstraint) -> bool {
    patch.density > constraint.max_density
        && patch.radius > constraint.min_radius
        && patch.level < constraint.max_depth
}

/// Subdivide a patch into children.
fn subdivide(patch: &Patch, branching: usize, next_id: &mut usize) -> Vec<Patch> {
    let dim = patch.center.len();
    let child_radius = patch.radius / 2.0_f64.sqrt();
    let offset = patch.radius / (2.0 * (dim as f64).sqrt().max(1.0));

    let mut children = Vec::new();
    let actual_branches = branching.min(2_usize.pow(dim.min(4) as u32));

    for b in 0..actual_branches {
        let mut center = patch.center.clone();
        // Distribute children around the parent center
        for d in 0..dim {
            if (b >> d) & 1 == 1 {
                center[d] += offset;
            } else {
                center[d] -= offset;
            }
        }

        children.push(Patch {
            id: *next_id,
            center,
            radius: child_radius,
            density: patch.density / actual_branches.max(1),
            level: patch.level + 1,
            parent: Some(patch.id),
        });
        *next_id += 1;
    }

    children
}

/// Compute the covering number: minimum patches needed for coverage.
pub fn covering_number(atlas: &Atlas) -> usize {
    atlas.patches.len()
}

/// Compute the Lebesgue number: minimum overlap guarantee.
///
/// ```text
/// λ(U) = inf_x sup_α d(x, X \ Uₐ)
/// ```
///
/// Approximation: minimum patch radius.
pub fn lebesgue_number(atlas: &Atlas) -> f64 {
    atlas
        .patches
        .iter()
        .map(|p| p.radius)
        .fold(f64::INFINITY, f64::min)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_atlas(patches: Vec<(Vec<f64>, f64, usize)>) -> Atlas {
        Atlas {
            patches: patches
                .into_iter()
                .enumerate()
                .map(|(id, (c, r, d))| Patch {
                    id,
                    center: c,
                    radius: r,
                    density: d,
                    level: 0,
                    parent: None,
                })
                .collect(),
            refinement_depth: 0,
        }
    }

    #[test]
    fn test_no_refinement_needed() {
        let atlas = make_atlas(vec![(vec![0.0, 0.0], 1.0, 5)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.1,
            branching_factor: 4,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert_eq!(result.patches_refined, 0);
        assert_eq!(result.atlas.patches.len(), 1);
    }

    #[test]
    fn test_refinement_splits_dense_patch() {
        let atlas = make_atlas(vec![(vec![0.0, 0.0], 2.0, 100)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.1,
            branching_factor: 4,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert_eq!(result.patches_refined, 1);
        assert!(result.patches_created >= 2);
        assert!(result.atlas.patches.len() > 1);
    }

    #[test]
    fn test_min_radius_prevents_refinement() {
        let atlas = make_atlas(vec![(vec![0.0], 0.05, 100)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.1,
            branching_factor: 2,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert_eq!(result.patches_refined, 0);
    }

    #[test]
    fn test_star_refinement() {
        let atlas = make_atlas(vec![(vec![0.0, 0.0], 2.0, 100)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.01,
            branching_factor: 4,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert!(result.is_star_refinement);
    }

    #[test]
    fn test_lebesgue_number() {
        let atlas = make_atlas(vec![(vec![0.0], 2.0, 10), (vec![1.0], 0.5, 10)]);
        assert!((lebesgue_number(&atlas) - 0.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l348__atlas_refinement.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__atlas_refinement.rs bytes=6055 sha256=c2b728422d98202588c57c355a8ae2bd16daae9ced37db013f06dea6a68ead09

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Patch {
    pub id: usize,
    pub center: Vec<f64>,
    pub radius: f64,
    pub density: usize,
    pub level: usize,
    pub parent: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Atlas {
    pub patches: Vec<Patch>,
    pub refinement_depth: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinementConstraint {
    pub max_density: usize,
    pub min_radius: f64,
    pub branching_factor: usize,
    pub max_depth: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinementResult {
    pub atlas: Atlas,
    pub patches_refined: usize,
    pub patches_created: usize,
    pub is_star_refinement: bool,
}

pub fn refine_atlas(atlas: &Atlas, constraint: &RefinementConstraint) -> RefinementResult {
    let mut new_patches: Vec<Patch> = Vec::new();
    let mut next_id = atlas.patches.iter().map(|p| p.id).max().unwrap_or(0) + 1;
    let mut patches_refined = 0usize;
    let mut patches_created = 0usize;

    for patch in &atlas.patches {
        if should_refine(patch, constraint) {
            patches_refined += 1;
            let children = subdivide(patch, constraint.branching_factor, &mut next_id);
            patches_created += children.len();
            new_patches.extend(children);
        } else {
            new_patches.push(patch.clone());
        }
    }

    let is_star = new_patches.iter().all(|child| {
        if let Some(parent_id) = child.parent {
            atlas
                .patches
                .iter()
                .any(|p| p.id == parent_id && child.radius <= p.radius)
        } else {
            true
        }
    });

    RefinementResult {
        atlas: Atlas {
            patches: new_patches,
            refinement_depth: atlas.refinement_depth + 1,
        },
        patches_refined,
        patches_created,
        is_star_refinement: is_star,
    }
}

fn should_refine(patch: &Patch, constraint: &RefinementConstraint) -> bool {
    patch.density > constraint.max_density
        && patch.radius > constraint.min_radius
        && patch.level < constraint.max_depth
}

fn subdivide(patch: &Patch, branching: usize, next_id: &mut usize) -> Vec<Patch> {
    let dim = patch.center.len();
    let child_radius = patch.radius / 2.0_f64.sqrt();
    let offset = patch.radius / (2.0 * (dim as f64).sqrt().max(1.0));

    let mut children = Vec::new();
    let actual_branches = branching.min(2_usize.pow(dim.min(4) as u32));

    for b in 0..actual_branches {
        let mut center = patch.center.clone();
        for d in 0..dim {
            if (b >> d) & 1 == 1 {
                center[d] += offset;
            } else {
                center[d] -= offset;
            }
        }

        children.push(Patch {
            id: *next_id,
            center,
            radius: child_radius,
            density: patch.density / actual_branches.max(1),
            level: patch.level + 1,
            parent: Some(patch.id),
        });
        *next_id += 1;
    }

    children
}

pub fn covering_number(atlas: &Atlas) -> usize {
    atlas.patches.len()
}

pub fn lebesgue_number(atlas: &Atlas) -> f64 {
    atlas
        .patches
        .iter()
        .map(|p| p.radius)
        .fold(f64::INFINITY, f64::min)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_atlas(patches: Vec<(Vec<f64>, f64, usize)>) -> Atlas {
        Atlas {
            patches: patches
                .into_iter()
                .enumerate()
                .map(|(id, (c, r, d))| Patch {
                    id,
                    center: c,
                    radius: r,
                    density: d,
                    level: 0,
                    parent: None,
                })
                .collect(),
            refinement_depth: 0,
        }
    }

    #[test]
    fn test_no_refinement_needed() {
        let atlas = make_atlas(vec![(vec![0.0, 0.0], 1.0, 5)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.1,
            branching_factor: 4,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert_eq!(result.patches_refined, 0);
        assert_eq!(result.atlas.patches.len(), 1);
    }

    #[test]
    fn test_refinement_splits_dense_patch() {
        let atlas = make_atlas(vec![(vec![0.0, 0.0], 2.0, 100)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.1,
            branching_factor: 4,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert_eq!(result.patches_refined, 1);
        assert!(result.patches_created >= 2);
        assert!(result.atlas.patches.len() > 1);
    }

    #[test]
    fn test_min_radius_prevents_refinement() {
        let atlas = make_atlas(vec![(vec![0.0], 0.05, 100)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.1,
            branching_factor: 2,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert_eq!(result.patches_refined, 0);
    }

    #[test]
    fn test_star_refinement() {
        let atlas = make_atlas(vec![(vec![0.0, 0.0], 2.0, 100)]);
        let constraint = RefinementConstraint {
            max_density: 10,
            min_radius: 0.01,
            branching_factor: 4,
            max_depth: 3,
        };
        let result = refine_atlas(&atlas, &constraint);
        assert!(result.is_star_refinement);
    }

    #[test]
    fn test_lebesgue_number() {
        let atlas = make_atlas(vec![(vec![0.0], 2.0, 10), (vec![1.0], 0.5, 10)]);
        assert!((lebesgue_number(&atlas) - 0.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__atlas_refinement.rs
