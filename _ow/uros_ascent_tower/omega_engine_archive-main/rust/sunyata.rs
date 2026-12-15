// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_22__sunyata.rs bytes=8153 sha256=eb498b8c5cb111e25b097be4bb0229bb8a7de6a4a942f7a7c07571d70b30f0f4
//! --- yaml
//! title: sunyata
//! lambda: L071_22
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Nāgārjuna's Śūnyatā as Universal Non-Separation
//! substrate: Rust
//! ---
//!
//! # L071_22 — Nāgārjuna's Śūnyatā (Emptiness)
//!
//! **Bounty 557:** All phenomena lack inherent existence — formalize as:
//! no object in the dependent-origination category has an identity morphism
//! that does not factor through other objects. Everything is relationally constituted.
//!
//! ## The Category
//!
//! **Dependent Origination Category:** $\mathbf{DO}$ — objects are phenomena,
//! morphisms are "depends-on" relations (pratītyasamutpāda).
//!
//! ## The Theorem
//!
//! **Śūnyatā Criterion:** An object $A$ has inherent existence (svabhāva) iff
//! its identity $\mathrm{id}_A$ does NOT factor through any other object.
//! Nāgārjuna claims: for all $A$ in $\mathbf{DO}$, $\mathrm{id}_A$ factors as
//! $A \xrightarrow{f} B \xrightarrow{g} A$ for some $B \neq A$.
//!
//! Formally: NO object in $\mathbf{DO}$ is a **retract-free** object.
//! Every identity factors through the web of relations.
//!
//! ## The Obstruction
//!
//! If $\mathbf{DO}$ has a terminal object 1, then 1 has trivially
//! non-factoring identity (there's only one morphism 1 → 1).
//! Nāgārjuna would say: the terminal object is itself empty
//! (it's "defined" only by its relation to all other objects
//! via the unique morphisms A → 1). The obstruction is whether
//! "inherent existence" can even be formulated without circularity.

use std::collections::BTreeMap;

// ============================================================================
// Core Types
// ============================================================================

/// A phenomenon: an object in the dependent origination category.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Phenomenon {
    pub name: String,
}

/// A dependence relation: a morphism in DO.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependence {
    pub from: Phenomenon,
    pub to: Phenomenon,
}

/// The dependent origination category.
#[derive(Debug, Clone)]
pub struct DependentOrigination {
    pub phenomena: Vec<Phenomenon>,
    pub dependencies: Vec<Dependence>,
}

/// Śūnyatā verdict for a single phenomenon.
#[derive(Debug, Clone)]
pub struct SunyataVerdict {
    pub phenomenon: Phenomenon,
    /// Does id_A factor through some other B?
    pub identity_factors: bool,
    /// The mediating objects through which id_A factors.
    pub mediators: Vec<Phenomenon>,
    /// Is the phenomenon empty (śūnya)?
    pub is_empty: bool,
}

/// Global verdict.
#[derive(Debug, Clone)]
pub struct GlobalSunyataVerdict {
    /// Are ALL phenomena empty?
    pub universal_emptiness: bool,
    /// Phenomena with unfactored identities (alleged svabhāva).
    pub svabhava_candidates: Vec<Phenomenon>,
    /// Total number of phenomena.
    pub total_phenomena: usize,
}

// ============================================================================
// The Emptiness Verification
// ============================================================================

/// **Theorem (Universal Emptiness):**
///
/// For each phenomenon A in DO, check whether id_A factors as
/// A → B → A for some B ≠ A (with the composition = id_A).
///
/// In our formalization: A's identity factors iff there exists B
/// such that both A → B and B → A exist in the dependence graph.
/// This is the "mutual dependence" criterion: A depends on B and
/// B depends on A.
pub fn check_sunyata(category: &DependentOrigination, phenomenon: &Phenomenon) -> SunyataVerdict {
    let mediators: Vec<Phenomenon> = category
        .phenomena
        .iter()
        .filter(|b| *b != phenomenon)
        .filter(|b| {
            // A → B exists AND B → A exists
            let a_to_b = category
                .dependencies
                .iter()
                .any(|d| d.from == *phenomenon && d.to == **b);
            let b_to_a = category
                .dependencies
                .iter()
                .any(|d| d.from == **b && d.to == *phenomenon);
            a_to_b && b_to_a
        })
        .cloned()
        .collect();

    let factors = !mediators.is_empty();

    SunyataVerdict {
        phenomenon: phenomenon.clone(),
        identity_factors: factors,
        mediators,
        is_empty: factors, // Empty iff identity factors
    }
}

/// Check universal emptiness across all phenomena.
pub fn verify_universal_emptiness(category: &DependentOrigination) -> GlobalSunyataVerdict {
    let verdicts: Vec<SunyataVerdict> = category
        .phenomena
        .iter()
        .map(|p| check_sunyata(category, p))
        .collect();

    let svabhava: Vec<Phenomenon> = verdicts
        .iter()
        .filter(|v| !v.is_empty)
        .map(|v| v.phenomenon.clone())
        .collect();

    GlobalSunyataVerdict {
        universal_emptiness: svabhava.is_empty(),
        svabhava_candidates: svabhava,
        total_phenomena: category.phenomena.len(),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn mutual_dependence_category() -> DependentOrigination {
        let a = Phenomenon {
            name: "fire".into(),
        };
        let b = Phenomenon {
            name: "fuel".into(),
        };
        let c = Phenomenon {
            name: "heat".into(),
        };
        DependentOrigination {
            phenomena: vec![a.clone(), b.clone(), c.clone()],
            dependencies: vec![
                Dependence {
                    from: a.clone(),
                    to: b.clone(),
                }, // fire depends on fuel
                Dependence {
                    from: b.clone(),
                    to: a.clone(),
                }, // fuel depends on fire
                Dependence {
                    from: a.clone(),
                    to: c.clone(),
                }, // fire depends on heat
                Dependence {
                    from: c.clone(),
                    to: a.clone(),
                }, // heat depends on fire
                Dependence {
                    from: b.clone(),
                    to: c.clone(),
                }, // fuel depends on heat
                Dependence {
                    from: c.clone(),
                    to: b.clone(),
                }, // heat depends on fuel
            ],
        }
    }

    #[test]
    fn test_universal_emptiness() {
        let cat = mutual_dependence_category();
        let v = verify_universal_emptiness(&cat);
        assert!(
            v.universal_emptiness,
            "All phenomena are empty (śūnya) in mutual dependence"
        );
        assert!(
            v.svabhava_candidates.is_empty(),
            "No phenomenon has inherent existence"
        );
    }

    #[test]
    fn test_isolated_phenomenon_has_svabhava() {
        let a = Phenomenon {
            name: "absolute".into(),
        };
        let b = Phenomenon {
            name: "relative".into(),
        };
        let cat = DependentOrigination {
            phenomena: vec![a.clone(), b.clone()],
            dependencies: vec![
                Dependence {
                    from: b.clone(),
                    to: a.clone(),
                }, // b depends on a
                   // But a does NOT depend on b → a has svabhāva
            ],
        };
        let v = verify_universal_emptiness(&cat);
        assert!(
            !v.universal_emptiness,
            "Isolated phenomenon has svabhāva (inherent existence)"
        );
        assert!(
            v.svabhava_candidates.contains(&a),
            "'absolute' has unfactored identity"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_22__sunyata.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__sunyata.rs bytes=4915 sha256=74f67bc277b4d06ff2ab9d4dbdc546edf4dda9ac5373a1d584a9b4b8d08317e1

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Phenomenon {
    pub name: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependence {
    pub from: Phenomenon,
    pub to: Phenomenon,
}

#[derive(Debug, Clone)]
pub struct DependentOrigination {
    pub phenomena: Vec<Phenomenon>,
    pub dependencies: Vec<Dependence>,
}

#[derive(Debug, Clone)]
pub struct SunyataVerdict {
    pub phenomenon: Phenomenon,
    pub identity_factors: bool,
    pub mediators: Vec<Phenomenon>,
    pub is_empty: bool,
}

#[derive(Debug, Clone)]
pub struct GlobalSunyataVerdict {
    pub universal_emptiness: bool,
    pub svabhava_candidates: Vec<Phenomenon>,
    pub total_phenomena: usize,
}

pub fn check_sunyata(category: &DependentOrigination, phenomenon: &Phenomenon) -> SunyataVerdict {
    let mediators: Vec<Phenomenon> = category
        .phenomena
        .iter()
        .filter(|b| *b != phenomenon)
        .filter(|b| {
            let a_to_b = category
                .dependencies
                .iter()
                .any(|d| d.from == *phenomenon && d.to == **b);
            let b_to_a = category
                .dependencies
                .iter()
                .any(|d| d.from == **b && d.to == *phenomenon);
            a_to_b && b_to_a
        })
        .cloned()
        .collect();

    let factors = !mediators.is_empty();

    SunyataVerdict {
        phenomenon: phenomenon.clone(),
        identity_factors: factors,
        mediators,
        is_empty: factors, // Empty iff identity factors
    }
}

pub fn verify_universal_emptiness(category: &DependentOrigination) -> GlobalSunyataVerdict {
    let verdicts: Vec<SunyataVerdict> = category
        .phenomena
        .iter()
        .map(|p| check_sunyata(category, p))
        .collect();

    let svabhava: Vec<Phenomenon> = verdicts
        .iter()
        .filter(|v| !v.is_empty)
        .map(|v| v.phenomenon.clone())
        .collect();

    GlobalSunyataVerdict {
        universal_emptiness: svabhava.is_empty(),
        svabhava_candidates: svabhava,
        total_phenomena: category.phenomena.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mutual_dependence_category() -> DependentOrigination {
        let a = Phenomenon {
            name: "fire".into(),
        };
        let b = Phenomenon {
            name: "fuel".into(),
        };
        let c = Phenomenon {
            name: "heat".into(),
        };
        DependentOrigination {
            phenomena: vec![a.clone(), b.clone(), c.clone()],
            dependencies: vec![
                Dependence {
                    from: a.clone(),
                    to: b.clone(),
                }, // fire depends on fuel
                Dependence {
                    from: b.clone(),
                    to: a.clone(),
                }, // fuel depends on fire
                Dependence {
                    from: a.clone(),
                    to: c.clone(),
                }, // fire depends on heat
                Dependence {
                    from: c.clone(),
                    to: a.clone(),
                }, // heat depends on fire
                Dependence {
                    from: b.clone(),
                    to: c.clone(),
                }, // fuel depends on heat
                Dependence {
                    from: c.clone(),
                    to: b.clone(),
                }, // heat depends on fuel
            ],
        }
    }

    #[test]
    fn test_universal_emptiness() {
        let cat = mutual_dependence_category();
        let v = verify_universal_emptiness(&cat);
        assert!(
            v.universal_emptiness,
            "All phenomena are empty (śūnya) in mutual dependence"
        );
        assert!(
            v.svabhava_candidates.is_empty(),
            "No phenomenon has inherent existence"
        );
    }

    #[test]
    fn test_isolated_phenomenon_has_svabhava() {
        let a = Phenomenon {
            name: "absolute".into(),
        };
        let b = Phenomenon {
            name: "relative".into(),
        };
        let cat = DependentOrigination {
            phenomena: vec![a.clone(), b.clone()],
            dependencies: vec![
                Dependence {
                    from: b.clone(),
                    to: a.clone(),
                }, // b depends on a
            ],
        };
        let v = verify_universal_emptiness(&cat);
        assert!(
            !v.universal_emptiness,
            "Isolated phenomenon has svabhāva (inherent existence)"
        );
        assert!(
            v.svabhava_candidates.contains(&a),
            "'absolute' has unfactored identity"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__sunyata.rs
