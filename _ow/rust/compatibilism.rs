// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_20__compatibilism.rs bytes=7748 sha256=c5a201b6d18dff6fe5a02bc9d3094d43faee82e6800f569d21db617c5ac27d74
//! --- yaml
//! title: compatibilism
//! lambda: L071_20
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Frankfurt's Compatibilism as Coherent Nested Desire Sheaf
//! substrate: Rust
//! ---
//!
//! # L071_20 — Frankfurt's Compatibilism
//!
//! **Bounty 555:** Free will is not the absence of causal determination but
//! the alignment of first-order desires with second-order volitions — formalize
//! as a coherent section of the nested desire sheaf.
//!
//! ## The Category
//!
//! **Desire Site:** $\mathcal{D}$ — objects are desire-levels (1st-order, 2nd-order, ...),
//! morphisms are "volition-about" relations (n+1 evaluates n).
//!
//! **Desire Sheaf:** $\mathcal{W}: \mathcal{D}^{op} \to \mathbf{Set}$
//!   $\mathcal{W}(n) = \{ \text{desires at level } n \}$
//!   $\rho_{n+1 \to n}:$ restriction = "what level n+1 wants level n to want"
//!
//! ## The Theorem
//!
//! **Frankfurt's Criterion:** An agent has free will iff the desire sheaf
//! $\mathcal{W}$ has a **coherent global section** — a section $s$ where
//! $s(n+1)$ endorses $s(n)$ for all $n$.
//!
//! - **Free will = sheaf condition satisfied:** $\rho(s_{n+1}) = s_n$ (desires align).
//! - **Unfree = H¹ tear:** $\rho(s_{n+1}) \neq s_n$ (desires conflict).
//! - **Wanton = no section at all:** the agent has first-order desires but
//!   no second-order volitions (the presheaf is undefined above level 1).
//!
//! ## The Obstruction
//!
//! Infinite regress: if the hierarchy has no terminal object (no highest-order
//! volition), then the inverse limit $\varprojlim \mathcal{W}$ may be empty.
//! This is the **Frankfurt Regress Obstruction**: free will requires a fixed
//! point in the volition hierarchy.

use std::collections::BTreeMap;

// ============================================================================
// Core Types
// ============================================================================

/// A desire level: 1st-order = direct desire, 2nd-order = volition about desires.
pub type DesireLevel = usize;

/// A desire at a given level.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Desire {
    pub level: DesireLevel,
    pub content: String,
}

/// The nested desire sheaf: W(n) = desires at level n.
#[derive(Debug, Clone)]
pub struct DesireSheaf {
    pub sections: BTreeMap<DesireLevel, Vec<Desire>>,
    /// The endorsement relation: does level n+1 endorse level n's desire?
    pub endorsements: BTreeMap<(DesireLevel, String), bool>,
}

/// Free will verdict.
#[derive(Debug, Clone)]
pub struct FreeWillVerdict {
    /// Does the desire sheaf have a coherent global section?
    pub has_coherent_section: bool,
    /// Levels where desires conflict (H¹ tears).
    pub conflict_levels: Vec<DesireLevel>,
    /// Is the agent a "wanton" (no higher-order volitions)?
    pub is_wanton: bool,
    /// H¹ obstruction.
    pub h1_obstruction: f64,
    /// Maximum desire level (depth of volition hierarchy).
    pub max_level: usize,
}

// ============================================================================
// The Coherence Check
// ============================================================================

/// **Theorem (Frankfurt's Compatibilism):**
///
/// An agent has free will iff ∀ levels n: the second-order volition at n+1
/// endorses the first-order desire at n. This is precisely the sheaf gluing
/// condition: sections at adjacent levels must agree on their overlap
/// (the endorsement relation).
///
/// H¹ > 0 iff there exists a level where desires and volitions conflict.
pub fn check_free_will(sheaf: &DesireSheaf) -> FreeWillVerdict {
    let max_level = sheaf.sections.keys().copied().max().unwrap_or(0);

    // A wanton has only level-1 desires, no higher volitions
    let is_wanton = max_level < 2;

    // Check coherence at each level boundary
    let conflicts: Vec<DesireLevel> = (1..max_level)
        .filter(|&level| {
            let lower_desires = sheaf.sections.get(&level);
            let upper_desires = sheaf.sections.get(&(level + 1));
            match (lower_desires, upper_desires) {
                (Some(lower), Some(_upper)) => {
                    // Check if upper level endorses all lower desires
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

// ============================================================================
// Tests
// ============================================================================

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_20__compatibilism.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__compatibilism.rs bytes=4340 sha256=92aae381f0fca59d71c40dfb7cde8c485761341a6aa207d99b93ea9014950dcd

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__compatibilism.rs
