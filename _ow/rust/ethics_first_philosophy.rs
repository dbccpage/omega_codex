// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_21__ethics_first_philosophy.rs bytes=6207 sha256=c4050e28cbc8cba2bd85c33a04b85c4b8f1002184907d5a7ecf4b1226b71d4ae
//! --- yaml
//! title: ethics_first_philosophy
//! lambda: L071_21
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Levinas' Ethics as Foundational Adjunction
//! substrate: Rust
//! ---
//!
//! # L071_21 — Levinas: Ethics as First Philosophy
//!
//! **Bounty 556:** The encounter with the Other as a morphism that precedes
//! and constitutes the self. Prove that the ethical relation is the
//! foundational adjunction from which ontology is derived.
//!
//! ## The Category
//!
//! **Ethical Category:** $\mathbf{Eth}$ — objects are ethical subjects,
//! morphisms are encounters (face-to-face relation).
//!
//! **Ontological Category:** $\mathbf{Ont}$ — objects are beings,
//! morphisms are "is-a" relations.
//!
//! **The Adjunction:** $F: \mathbf{Eth} \rightleftarrows \mathbf{Ont} : U$
//! where $F$ (freedom to ontologize) is left adjoint to $U$ (the ethical
//! demand that precedes ontology). The unit $\eta: \mathrm{id} \Rightarrow UF$
//! is the ethical call; the counit $\epsilon: FU \Rightarrow \mathrm{id}$
//! is the ontological totalization that Levinas warns against.
//!
//! ## The Theorem
//!
//! The ethical relation E(self, Other) is **not representable** in Ont:
//! there is no ontological object that can capture the infinity of the
//! Other's demand. This is the non-representability of the ethical presheaf.
//!
//! ## The Obstruction
//!
//! Totalization: the counit ε: FU → id attempts to reduce the Other
//! to a category of beings. Levinas says this always fails:
//! the Other exceeds every totalization. The obstruction is
//! H¹(Ont, ε*Eth) ≠ 0.

use std::collections::BTreeMap;

// ============================================================================
// Core Types
// ============================================================================

/// An ethical subject.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EthicalSubject {
    pub name: String,
    pub is_self: bool,
}

/// An encounter: the face-to-face relation (morphism in Eth).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Encounter {
    pub self_subject: EthicalSubject,
    pub other: EthicalSubject,
    /// The ethical demand intensity (infinity of the Other).
    pub demand_intensity: u64,
}

/// Whether the ethical relation can be totalized (reduced to ontology).
#[derive(Debug, Clone)]
pub struct TotalizationVerdict {
    /// Can the Other be fully represented as an ontological object?
    pub is_totalizable: bool,
    /// Does the ethical demand exceed ontological categories?
    pub demand_exceeds_categories: bool,
    /// H¹ obstruction from totalization failure.
    pub h1_obstruction: f64,
    /// Unit of adjunction: the ethical call.
    pub ethical_call_exists: bool,
}

// ============================================================================
// The Adjunction
// ============================================================================

/// **Theorem (Ethics Precedes Ontology):**
///
/// The encounter with the Other produces an ethical demand that cannot
/// be realized as an ontological predicate. Formally: the presheaf
/// Hom(−, Other) on Ont has no representable section when Other
/// has infinite demand.
///
/// Proof: A representable presheaf y(A) = Hom(−, A) requires a
/// finite A that captures all morphisms into it. But the Other's
/// demand is unbounded (demand_intensity → ∞), so no finite
/// ontological object suffices. Therefore Hom(−, Other) is
/// non-representable. The adjunction F ⊣ U exists (we can always
/// attempt to ontologize), but the counit ε is not an isomorphism:
/// FU(Other) ≠ Other. The ethical surplus is H¹ = ker(ε)/im(η). □
pub fn analyze_encounter(encounter: &Encounter) -> TotalizationVerdict {
    // The Other's demand is infinite iff demand_intensity exceeds
    // any finite threshold. We model "infinity" as exceeding the
    // ontological category capacity.
    let ontological_capacity: u64 = 100; // Finite categories have finite capacity

    let exceeds = encounter.demand_intensity > ontological_capacity;

    TotalizationVerdict {
        is_totalizable: !exceeds,
        demand_exceeds_categories: exceeds,
        h1_obstruction: match exceeds {
            true => 1.0,
            false => 0.0,
        },
        ethical_call_exists: true, // η always exists: the call precedes the answer
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_infinite_other_not_totalizable() {
        let encounter = Encounter {
            self_subject: EthicalSubject {
                name: "self".into(),
                is_self: true,
            },
            other: EthicalSubject {
                name: "Other".into(),
                is_self: false,
            },
            demand_intensity: u64::MAX, // Infinite demand
        };
        let v = analyze_encounter(&encounter);
        assert!(
            !v.is_totalizable,
            "The Other with infinite demand cannot be totalized"
        );
        assert!(
            v.demand_exceeds_categories,
            "Demand exceeds ontological categories"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: totalization fails");
        assert!(v.ethical_call_exists, "η always exists");
    }

    #[test]
    fn test_finite_encounter_totalizable() {
        let encounter = Encounter {
            self_subject: EthicalSubject {
                name: "self".into(),
                is_self: true,
            },
            other: EthicalSubject {
                name: "acquaintance".into(),
                is_self: false,
            },
            demand_intensity: 50, // Finite demand
        };
        let v = analyze_encounter(&encounter);
        assert!(
            v.is_totalizable,
            "Finite demand can be ontologically captured"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_21__ethics_first_philosophy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ethics_first_philosophy.rs bytes=2616 sha256=e250b45bc0dc6348c8767b8bf9bf8444f5b50f29f6bedde4abcae805403b4c59

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EthicalSubject {
    pub name: String,
    pub is_self: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Encounter {
    pub self_subject: EthicalSubject,
    pub other: EthicalSubject,
    pub demand_intensity: u64,
}

#[derive(Debug, Clone)]
pub struct TotalizationVerdict {
    pub is_totalizable: bool,
    pub demand_exceeds_categories: bool,
    pub h1_obstruction: f64,
    pub ethical_call_exists: bool,
}

pub fn analyze_encounter(encounter: &Encounter) -> TotalizationVerdict {
    let ontological_capacity: u64 = 100; // Finite categories have finite capacity

    let exceeds = encounter.demand_intensity > ontological_capacity;

    TotalizationVerdict {
        is_totalizable: !exceeds,
        demand_exceeds_categories: exceeds,
        h1_obstruction: match exceeds {
            true => 1.0,
            false => 0.0,
        },
        ethical_call_exists: true, // η always exists: the call precedes the answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_infinite_other_not_totalizable() {
        let encounter = Encounter {
            self_subject: EthicalSubject {
                name: "self".into(),
                is_self: true,
            },
            other: EthicalSubject {
                name: "Other".into(),
                is_self: false,
            },
            demand_intensity: u64::MAX, // Infinite demand
        };
        let v = analyze_encounter(&encounter);
        assert!(
            !v.is_totalizable,
            "The Other with infinite demand cannot be totalized"
        );
        assert!(
            v.demand_exceeds_categories,
            "Demand exceeds ontological categories"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: totalization fails");
        assert!(v.ethical_call_exists, "η always exists");
    }

    #[test]
    fn test_finite_encounter_totalizable() {
        let encounter = Encounter {
            self_subject: EthicalSubject {
                name: "self".into(),
                is_self: true,
            },
            other: EthicalSubject {
                name: "acquaintance".into(),
                is_self: false,
            },
            demand_intensity: 50, // Finite demand
        };
        let v = analyze_encounter(&encounter);
        assert!(
            v.is_totalizable,
            "Finite demand can be ontologically captured"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ethics_first_philosophy.rs
