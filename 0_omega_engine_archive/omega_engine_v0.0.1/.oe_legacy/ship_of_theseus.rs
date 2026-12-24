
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
