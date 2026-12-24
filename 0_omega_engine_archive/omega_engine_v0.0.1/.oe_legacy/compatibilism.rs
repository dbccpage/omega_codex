
use std::collections::BTreeMap;

pub type DesireLevel = usize;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Desire {
    pub level: DesireLevel,
    pub content: String,
}

#[derive(Debug, Clone)]
pub struct DesireSheaf {
    pub sections: BTreeMap<DesireLevel, Vec<Desire>>,
    pub endorsements: BTreeMap<(DesireLevel, String), bool>,
}

#[derive(Debug, Clone)]
pub struct FreeWillVerdict {
    pub has_coherent_section: bool,
    pub conflict_levels: Vec<DesireLevel>,
    pub is_wanton: bool,
    pub h1_obstruction: f64,
    pub max_level: usize,
}

pub fn check_free_will(sheaf: &DesireSheaf) -> FreeWillVerdict {
    let max_level = sheaf.sections.keys().copied().max().unwrap_or(0);

    let is_wanton = max_level < 2;

    let conflicts: Vec<DesireLevel> = (1..max_level)
        .filter(|&level| {
            let lower_desires = sheaf.sections.get(&level);
            let upper_desires = sheaf.sections.get(&(level + 1));
            match (lower_desires, upper_desires) {
                (Some(lower), Some(_upper)) => {
                    lower.iter().any(|d| {
                        let key = (level + 1, d.content.clone());
                        sheaf.endorsements.get(&key).copied() != Some(true)
                    })
                }
                _ => false, // Missing level = no conflict (vacuously coherent)
            }
        })
        .collect();

    let has_coherent = conflicts.is_empty() && !is_wanton;

    FreeWillVerdict {
        has_coherent_section: has_coherent,
        conflict_levels: conflicts.clone(),
        is_wanton,
        h1_obstruction: match conflicts.is_empty() {
            true => 0.0,
            false => conflicts.len() as f64,
        },
        max_level,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coherent_desires_free_will() {
        let sheaf = DesireSheaf {
            sections: [
                (
                    1,
                    vec![Desire {
                        level: 1,
                        content: "eat".into(),
                    }],
                ),
                (
                    2,
                    vec![Desire {
                        level: 2,
                        content: "want_to_eat".into(),
                    }],
                ),
            ]
            .into_iter()
            .collect(),
            endorsements: [((2, "eat".into()), true)].into_iter().collect(),
        };
        let v = check_free_will(&sheaf);
        assert!(
            v.has_coherent_section,
            "Aligned desires → free will (coherent section)"
        );
        assert!(v.h1_obstruction < 1e-10, "H¹ = 0");
    }

    #[test]
    fn test_conflicting_desires_unfree() {
        let sheaf = DesireSheaf {
            sections: [
                (
                    1,
                    vec![Desire {
                        level: 1,
                        content: "smoke".into(),
                    }],
                ),
                (
                    2,
                    vec![Desire {
                        level: 2,
                        content: "not_want_to_smoke".into(),
                    }],
                ),
            ]
            .into_iter()
            .collect(),
            endorsements: [
                ((2, "smoke".into()), false), // 2nd-order rejects 1st-order
            ]
            .into_iter()
            .collect(),
        };
        let v = check_free_will(&sheaf);
        assert!(
            !v.has_coherent_section,
            "Conflicting desires → no free will (H¹ tear)"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: desire conflict");
    }

    #[test]
    fn test_wanton() {
        let sheaf = DesireSheaf {
            sections: [(
                1,
                vec![Desire {
                    level: 1,
                    content: "eat".into(),
                }],
            )]
            .into_iter()
            .collect(),
            endorsements: BTreeMap::new(),
        };
        let v = check_free_will(&sheaf);
        assert!(v.is_wanton, "Only level-1 desires → wanton");
    }
}
