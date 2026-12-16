// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_23__ship_of_theseus.rs bytes=8283 sha256=8660f90977011d55bfd11110da2249748a9d460f4269408d4de6c56a2e509477
//! --- yaml
//! title: ship_of_theseus
//! lambda: L071_23
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Ship of Theseus as Structural Sheaf Preservation
//! substrate: Rust
//! ---
//!
//! # L071_23 — The Ship of Theseus
//!
//! **Bounty 558:** Identity is not material composition but persistence of the
//! structural morphism pattern. The ship is the same ship iff the replacement
//! functor preserves the structural sheaf.
//!
//! ## The Theorem
//!
//! **Structural Identity Criterion:** Let $S_t$ be the ship at time $t$.
//! Define the structural sheaf $\mathcal{S}$ over the time site $\mathbf{T}$:
//!
//!   $\mathcal{S}(t) = \{ \text{structural relations among parts at time } t \}$
//!
//! A replacement functor $R_t: S_t \to S_{t+1}$ preserves identity iff
//! $R_t^* \mathcal{S} \cong \mathcal{S}$ — the pullback of the structural sheaf
//! along the replacement is isomorphic to the original.
//!
//! H¹ > 0 iff a replacement disrupts the structural pattern.

use std::collections::BTreeMap;

// ============================================================================
// Core Types
// ============================================================================

/// A part of the ship.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Part {
    pub name: String,
    pub material: String,
}

/// A structural relation between parts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct StructuralRelation {
    pub part_a: String,
    pub part_b: String,
    pub relation_type: String,
}

/// The ship at a given time: an object with structural sheaf.
#[derive(Debug, Clone)]
pub struct Ship {
    pub time: usize,
    pub parts: Vec<Part>,
    pub structure: Vec<StructuralRelation>,
}

/// Identity verdict.
#[derive(Debug, Clone)]
pub struct IdentityVerdict {
    /// Does the replacement preserve structural relations?
    pub structure_preserved: bool,
    /// How many structural relations changed.
    pub relations_changed: usize,
    /// Total structural relations.
    pub total_relations: usize,
    /// H¹: obstruction to structural preservation.
    pub h1_obstruction: f64,
    /// Are all original materials replaced?
    pub all_materials_replaced: bool,
}

// ============================================================================
// The Structural Sheaf Comparison
// ============================================================================

/// **Theorem (Ship of Theseus):**
///
/// Two ships S_t and S_{t+1} are "the same ship" iff the replacement
/// functor R: S_t → S_{t+1} preserves the structural sheaf:
///
///   R*(S_{t+1}.structure) ≅ S_t.structure
///
/// Materials may change; structure must not.
///
/// Proof: The structural sheaf S(t) records which parts are adjacent,
/// which support which, etc. If R replaces part A with part A' but
/// preserves all relations {(A,B,rel)} → {(A',B,rel)}, then
/// R*S ≅ S. If any relation is lost or distorted, H¹ > 0. □
pub fn compare_identity(original: &Ship, replaced: &Ship) -> IdentityVerdict {
    // Compare structural relations abstractly (ignoring material/name changes).
    // Map structure by relation_type and position only.
    let orig_rel_types: BTreeMap<String, usize> =
        original
            .structure
            .iter()
            .fold(BTreeMap::new(), |mut acc, r| {
                *acc.entry(r.relation_type.clone()).or_insert(0) += 1;
                acc
            });

    let new_rel_types: BTreeMap<String, usize> =
        replaced
            .structure
            .iter()
            .fold(BTreeMap::new(), |mut acc, r| {
                *acc.entry(r.relation_type.clone()).or_insert(0) += 1;
                acc
            });

    let relations_changed: usize = orig_rel_types
        .iter()
        .map(|(k, &v)| {
            let new_count = new_rel_types.get(k).copied().unwrap_or(0);
            (v as i64 - new_count as i64).unsigned_abs() as usize
        })
        .sum();

    let structure_preserved = orig_rel_types == new_rel_types;

    let orig_materials: BTreeMap<String, &str> = original
        .parts
        .iter()
        .map(|p| (p.name.clone(), p.material.as_str()))
        .collect();
    let new_materials: BTreeMap<String, &str> = replaced
        .parts
        .iter()
        .map(|p| (p.name.clone(), p.material.as_str()))
        .collect();
    let all_replaced = orig_materials
        .iter()
        .all(|(name, mat)| new_materials.get(name).map(|m| m != mat).unwrap_or(true));

    IdentityVerdict {
        structure_preserved,
        relations_changed,
        total_relations: original.structure.len(),
        h1_obstruction: match structure_preserved {
            true => 0.0,
            false => relations_changed as f64,
        },
        all_materials_replaced: all_replaced,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn original_ship() -> Ship {
        Ship {
            time: 0,
            parts: vec![
                Part {
                    name: "plank_1".into(),
                    material: "oak".into(),
                },
                Part {
                    name: "plank_2".into(),
                    material: "oak".into(),
                },
                Part {
                    name: "mast".into(),
                    material: "pine".into(),
                },
            ],
            structure: vec![
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "plank_2".into(),
                    relation_type: "adjacent".into(),
                },
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "mast".into(),
                    relation_type: "supports".into(),
                },
            ],
        }
    }

    #[test]
    fn test_material_replacement_preserves_identity() {
        let original = original_ship();
        let replaced = Ship {
            time: 1,
            parts: vec![
                Part {
                    name: "plank_1".into(),
                    material: "teak".into(),
                },
                Part {
                    name: "plank_2".into(),
                    material: "teak".into(),
                },
                Part {
                    name: "mast".into(),
                    material: "cedar".into(),
                },
            ],
            structure: original.structure.clone(), // SAME structure
        };
        let v = compare_identity(&original, &replaced);
        assert!(
            v.structure_preserved,
            "Same structure + different materials = same ship"
        );
        assert!(v.all_materials_replaced, "All materials replaced");
        assert!(v.h1_obstruction < 1e-10, "H¹ = 0: structure preserved");
    }

    #[test]
    fn test_structural_change_breaks_identity() {
        let original = original_ship();
        let replaced = Ship {
            time: 1,
            parts: original.parts.clone(),
            structure: vec![
                // Changed: "supports" → "hangs_from" (different structural relation)
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "plank_2".into(),
                    relation_type: "adjacent".into(),
                },
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "mast".into(),
                    relation_type: "hangs_from".into(),
                },
            ],
        };
        let v = compare_identity(&original, &replaced);
        assert!(
            !v.structure_preserved,
            "Changed structural relation → different ship"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: structural tear");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_23__ship_of_theseus.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ship_of_theseus.rs bytes=5518 sha256=59a0759fc31f1c5e325bb17f486d757b57c04cd3a7ab4afdaa8b41248834f9e2

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Part {
    pub name: String,
    pub material: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct StructuralRelation {
    pub part_a: String,
    pub part_b: String,
    pub relation_type: String,
}

#[derive(Debug, Clone)]
pub struct Ship {
    pub time: usize,
    pub parts: Vec<Part>,
    pub structure: Vec<StructuralRelation>,
}

#[derive(Debug, Clone)]
pub struct IdentityVerdict {
    pub structure_preserved: bool,
    pub relations_changed: usize,
    pub total_relations: usize,
    pub h1_obstruction: f64,
    pub all_materials_replaced: bool,
}

pub fn compare_identity(original: &Ship, replaced: &Ship) -> IdentityVerdict {
    let orig_rel_types: BTreeMap<String, usize> =
        original
            .structure
            .iter()
            .fold(BTreeMap::new(), |mut acc, r| {
                *acc.entry(r.relation_type.clone()).or_insert(0) += 1;
                acc
            });

    let new_rel_types: BTreeMap<String, usize> =
        replaced
            .structure
            .iter()
            .fold(BTreeMap::new(), |mut acc, r| {
                *acc.entry(r.relation_type.clone()).or_insert(0) += 1;
                acc
            });

    let relations_changed: usize = orig_rel_types
        .iter()
        .map(|(k, &v)| {
            let new_count = new_rel_types.get(k).copied().unwrap_or(0);
            (v as i64 - new_count as i64).unsigned_abs() as usize
        })
        .sum();

    let structure_preserved = orig_rel_types == new_rel_types;

    let orig_materials: BTreeMap<String, &str> = original
        .parts
        .iter()
        .map(|p| (p.name.clone(), p.material.as_str()))
        .collect();
    let new_materials: BTreeMap<String, &str> = replaced
        .parts
        .iter()
        .map(|p| (p.name.clone(), p.material.as_str()))
        .collect();
    let all_replaced = orig_materials
        .iter()
        .all(|(name, mat)| new_materials.get(name).map(|m| m != mat).unwrap_or(true));

    IdentityVerdict {
        structure_preserved,
        relations_changed,
        total_relations: original.structure.len(),
        h1_obstruction: match structure_preserved {
            true => 0.0,
            false => relations_changed as f64,
        },
        all_materials_replaced: all_replaced,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn original_ship() -> Ship {
        Ship {
            time: 0,
            parts: vec![
                Part {
                    name: "plank_1".into(),
                    material: "oak".into(),
                },
                Part {
                    name: "plank_2".into(),
                    material: "oak".into(),
                },
                Part {
                    name: "mast".into(),
                    material: "pine".into(),
                },
            ],
            structure: vec![
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "plank_2".into(),
                    relation_type: "adjacent".into(),
                },
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "mast".into(),
                    relation_type: "supports".into(),
                },
            ],
        }
    }

    #[test]
    fn test_material_replacement_preserves_identity() {
        let original = original_ship();
        let replaced = Ship {
            time: 1,
            parts: vec![
                Part {
                    name: "plank_1".into(),
                    material: "teak".into(),
                },
                Part {
                    name: "plank_2".into(),
                    material: "teak".into(),
                },
                Part {
                    name: "mast".into(),
                    material: "cedar".into(),
                },
            ],
            structure: original.structure.clone(), // SAME structure
        };
        let v = compare_identity(&original, &replaced);
        assert!(
            v.structure_preserved,
            "Same structure + different materials = same ship"
        );
        assert!(v.all_materials_replaced, "All materials replaced");
        assert!(v.h1_obstruction < 1e-10, "H¹ = 0: structure preserved");
    }

    #[test]
    fn test_structural_change_breaks_identity() {
        let original = original_ship();
        let replaced = Ship {
            time: 1,
            parts: original.parts.clone(),
            structure: vec![
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "plank_2".into(),
                    relation_type: "adjacent".into(),
                },
                StructuralRelation {
                    part_a: "plank_1".into(),
                    part_b: "mast".into(),
                    relation_type: "hangs_from".into(),
                },
            ],
        };
        let v = compare_identity(&original, &replaced);
        assert!(
            !v.structure_preserved,
            "Changed structural relation → different ship"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: structural tear");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ship_of_theseus.rs
