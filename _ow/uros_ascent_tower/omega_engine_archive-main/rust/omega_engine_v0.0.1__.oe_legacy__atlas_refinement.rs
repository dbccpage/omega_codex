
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
