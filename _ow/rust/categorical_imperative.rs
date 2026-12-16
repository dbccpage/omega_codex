// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_14__categorical_imperative.rs bytes=6422 sha256=06ffeba2f43a279f8fd6c91ab7af518f9c77665dfdc500cb80e2965149803eb5
//! --- yaml
//! title: categorical_imperative
//! lambda: L071_14
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Kant's Categorical Imperative as Universalizability Functor
//! substrate: Rust
//! ---
//!
//! # L071_14 — Kant's Categorical Imperative
//!
//! **Bounty 549:** An action maxim is moral iff the corresponding natural
//! transformation from individual-action to universal-law does not produce
//! a contradiction (H¹ tear) in the social manifold.
//!
//! ## The Obstruction
//!
//! **Universalizability Obstruction:** Universalizing a maxim M produces
//! a world W(M) where everyone acts on M. If W(M) is logically or
//! pragmatically contradictory, M fails the categorical imperative.
//! The contradiction is an H¹ tear: the social sheaf cannot glue
//! the universalized sections consistently.

use std::collections::BTreeSet;

// ============================================================================
// Core Types
// ============================================================================

/// An action maxim: "In situation S, I will do A."
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Maxim {
    pub situation: String,
    pub action: String,
    pub agent: String,
}

/// The universalized world: what happens when everyone follows the maxim.
#[derive(Debug, Clone)]
pub struct UniversalizedWorld {
    pub maxim: Maxim,
    pub agent_count: usize,
    pub is_contradictory: bool,
    pub contradiction_type: Option<ContradictionType>,
}

/// Types of contradiction under universalization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContradictionType {
    /// Logical contradiction: the universalized maxim is self-defeating.
    /// Example: "always lie" → language of assertion collapses → cannot lie.
    Logical,
    /// Pragmatic contradiction: rational agents could not will the universal law.
    /// Example: "never help others" → rational agent would want help.
    Pragmatic,
}

/// Moral status of a maxim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MoralStatus {
    /// Passes universalizability: morally permissible.
    Permissible,
    /// Fails universalizability: morally impermissible.
    Impermissible,
    /// Duty: required by the categorical imperative.
    Duty,
}

/// Verdict of the categorical imperative.
#[derive(Debug, Clone)]
pub struct CategoricalVerdict {
    pub maxim: Maxim,
    pub universalized: UniversalizedWorld,
    pub moral_status: MoralStatus,
    pub h1_tear: bool,
}

// ============================================================================
// The Universalizability Functor
// ============================================================================

/// **Theorem:** A maxim M is moral iff the natural transformation
/// η_M: Act_individual → Act_universal does not produce a contradiction.
///
/// η_M sends each individual's application of M to the universal law.
/// If η_M produces a consistent world, M is permissible.
/// If η_M produces a contradiction, M is impermissible.
///
/// The H¹ tear: universalizing M creates a cover of the social manifold
/// where local sections (individual maxims) cannot be glued into a
/// globally consistent law. □
pub fn universalize(maxim: &Maxim, agent_count: usize) -> UniversalizedWorld {
    // Classic Kantian examples encoded as pattern matches on maxim content
    let (is_contradictory, contradiction_type) = match maxim.action.as_str() {
        "lie" | "break_promise" | "false_promise" => {
            // Logical contradiction: if everyone lies, assertion is meaningless
            (true, Some(ContradictionType::Logical))
        }
        "steal" | "cheat" => {
            // Logical: if everyone steals, property concept collapses
            (true, Some(ContradictionType::Logical))
        }
        "never_help" | "cultivate_no_talents" => {
            // Pragmatic: rational agent could not will this
            (true, Some(ContradictionType::Pragmatic))
        }
        _ => {
            // Default: universalizable (no contradiction detected)
            (false, None)
        }
    };

    UniversalizedWorld {
        maxim: maxim.clone(),
        agent_count,
        is_contradictory,
        contradiction_type,
    }
}

/// Apply the full categorical imperative.
pub fn categorical_imperative(maxim: &Maxim) -> CategoricalVerdict {
    let universalized = universalize(maxim, 1_000_000);
    let moral_status = match universalized.is_contradictory {
        true => MoralStatus::Impermissible,
        false => MoralStatus::Permissible,
    };
    let h1_tear = universalized.is_contradictory;

    CategoricalVerdict {
        maxim: maxim.clone(),
        universalized,
        moral_status,
        h1_tear,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lying_fails_universalizability() {
        let m = Maxim {
            situation: "need_money".into(),
            action: "false_promise".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(
            v.moral_status,
            MoralStatus::Impermissible,
            "False promising is impermissible"
        );
        assert!(
            v.h1_tear,
            "H¹ tear: universalized false promises collapse assertion"
        );
    }

    #[test]
    fn test_honesty_passes() {
        let m = Maxim {
            situation: "any".into(),
            action: "tell_truth".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(
            v.moral_status,
            MoralStatus::Permissible,
            "Truth-telling is universalizable"
        );
        assert!(!v.h1_tear);
    }

    #[test]
    fn test_never_help_pragmatic_contradiction() {
        let m = Maxim {
            situation: "others_in_need".into(),
            action: "never_help".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(v.moral_status, MoralStatus::Impermissible);
        assert_eq!(
            v.universalized.contradiction_type,
            Some(ContradictionType::Pragmatic)
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_14__categorical_imperative.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__categorical_imperative.rs bytes=3515 sha256=6e2dc8ea2cf42db38ae6418a79350b0e156b904f23304c703ca7959620d044d0

use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Maxim {
    pub situation: String,
    pub action: String,
    pub agent: String,
}

#[derive(Debug, Clone)]
pub struct UniversalizedWorld {
    pub maxim: Maxim,
    pub agent_count: usize,
    pub is_contradictory: bool,
    pub contradiction_type: Option<ContradictionType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContradictionType {
    Logical,
    Pragmatic,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MoralStatus {
    Permissible,
    Impermissible,
    Duty,
}

#[derive(Debug, Clone)]
pub struct CategoricalVerdict {
    pub maxim: Maxim,
    pub universalized: UniversalizedWorld,
    pub moral_status: MoralStatus,
    pub h1_tear: bool,
}

pub fn universalize(maxim: &Maxim, agent_count: usize) -> UniversalizedWorld {
    let (is_contradictory, contradiction_type) = match maxim.action.as_str() {
        "lie" | "break_promise" | "false_promise" => {
            (true, Some(ContradictionType::Logical))
        }
        "steal" | "cheat" => {
            (true, Some(ContradictionType::Logical))
        }
        "never_help" | "cultivate_no_talents" => {
            (true, Some(ContradictionType::Pragmatic))
        }
        _ => {
            (false, None)
        }
    };

    UniversalizedWorld {
        maxim: maxim.clone(),
        agent_count,
        is_contradictory,
        contradiction_type,
    }
}

pub fn categorical_imperative(maxim: &Maxim) -> CategoricalVerdict {
    let universalized = universalize(maxim, 1_000_000);
    let moral_status = match universalized.is_contradictory {
        true => MoralStatus::Impermissible,
        false => MoralStatus::Permissible,
    };
    let h1_tear = universalized.is_contradictory;

    CategoricalVerdict {
        maxim: maxim.clone(),
        universalized,
        moral_status,
        h1_tear,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lying_fails_universalizability() {
        let m = Maxim {
            situation: "need_money".into(),
            action: "false_promise".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(
            v.moral_status,
            MoralStatus::Impermissible,
            "False promising is impermissible"
        );
        assert!(
            v.h1_tear,
            "H¹ tear: universalized false promises collapse assertion"
        );
    }

    #[test]
    fn test_honesty_passes() {
        let m = Maxim {
            situation: "any".into(),
            action: "tell_truth".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(
            v.moral_status,
            MoralStatus::Permissible,
            "Truth-telling is universalizable"
        );
        assert!(!v.h1_tear);
    }

    #[test]
    fn test_never_help_pragmatic_contradiction() {
        let m = Maxim {
            situation: "others_in_need".into(),
            action: "never_help".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(v.moral_status, MoralStatus::Impermissible);
        assert_eq!(
            v.universalized.contradiction_type,
            Some(ContradictionType::Pragmatic)
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__categorical_imperative.rs
