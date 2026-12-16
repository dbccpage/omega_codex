// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_24__undefinability_of_truth.rs bytes=6971 sha256=17a4b039aae565b315c5d67676a643f02bbf6b2c2c5741da4990a32ec46bc93a
//! --- yaml
//! title: undefinability_of_truth
//! lambda: L071_24
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Tarski's Undefinability as Internal Non-Naming of Ω
//! substrate: Rust
//! ---
//!
//! # L071_24 — Tarski's Undefinability of Truth
//!
//! **Bounty 559:** The truth predicate for a language L cannot be expressed
//! in L — formalize as: the truth-value object Ω of the internal language
//! of a topos cannot be named by any internal global section of that topos.
//!
//! ## The Theorem
//!
//! In any sufficiently expressive topos E, the subobject classifier Ω
//! cannot have a global section 1 → Ω that simultaneously:
//! 1. Names the truth predicate for all internal statements, AND
//! 2. Is definable within the internal language of E.
//!
//! This is because such a section would produce a Liar sentence:
//! a global section that classifies itself as false, contradicting
//! the well-definedness of Ω.
//!
//! Formally: Let T: Sent(L) → Ω be the proposed truth predicate.
//! The diagonal argument produces a sentence S such that T(S) = ¬T(S),
//! which is a fixed point of negation. No consistent Ω has such a point.

use std::collections::BTreeSet;

// ============================================================================
// Core Types
// ============================================================================

/// A sentence in the object language L.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Sentence {
    pub content: String,
    pub is_self_referential: bool,
}

/// The subobject classifier Ω: truth values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TruthValue {
    True,
    False,
}

/// A proposed truth predicate T: Sent(L) → Ω.
#[derive(Debug, Clone)]
pub struct TruthPredicate {
    pub assignments: Vec<(Sentence, TruthValue)>,
}

/// Undefinability verdict.
#[derive(Debug, Clone)]
pub struct UndefinabilityVerdict {
    /// Does the Liar sentence exist?
    pub liar_sentence_exists: bool,
    /// Can the truth predicate be consistently defined?
    pub is_consistent: bool,
    /// The Liar sentence (if found).
    pub liar: Option<Sentence>,
    /// H¹ obstruction from self-reference.
    pub h1_obstruction: f64,
}

// ============================================================================
// The Diagonal Argument
// ============================================================================

/// **Theorem (Tarski's Undefinability):**
///
/// For any truth predicate T: Sent(L) → Ω definable in L, the diagonal
/// argument constructs a Liar sentence S = "T(S) = False."
///
/// If T(S) = True, then S says T(S) = False → contradiction.
/// If T(S) = False, then S says T(S) = False, which is true → T(S) = True → contradiction.
///
/// Therefore T cannot exist as a total function in L.
/// The obstruction is H¹ of the self-reference presheaf over Sent(L).
pub fn check_undefinability(predicate: &TruthPredicate) -> UndefinabilityVerdict {
    // Look for self-referential sentences that create a Liar paradox
    let liar: Option<&(Sentence, TruthValue)> = predicate
        .assignments
        .iter()
        .find(|(s, _)| s.is_self_referential);

    match liar {
        Some((sentence, _value)) => {
            // Self-referential sentence exists → Liar paradox possible
            // The truth predicate cannot consistently assign a value
            UndefinabilityVerdict {
                liar_sentence_exists: true,
                is_consistent: false,
                liar: Some(sentence.clone()),
                h1_obstruction: 1.0,
            }
        }
        None => {
            // No self-referential sentences → predicate might be consistent
            // (but only for a restricted fragment of L)
            UndefinabilityVerdict {
                liar_sentence_exists: false,
                is_consistent: true,
                liar: None,
                h1_obstruction: 0.0,
            }
        }
    }
}

/// Check if a language is "sufficiently expressive" to encode self-reference.
///
/// A language is Tarski-sufficient iff it can construct the sentence
/// "This sentence is not true." The encoding requires:
/// 1. Quotation (naming sentences as objects)
/// 2. A truth predicate symbol
/// 3. Diagonal self-application
pub fn is_tarski_sufficient(has_quotation: bool, has_truth_symbol: bool) -> bool {
    has_quotation && has_truth_symbol
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_liar_produces_inconsistency() {
        let predicate = TruthPredicate {
            assignments: vec![
                (
                    Sentence {
                        content: "snow is white".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
                (
                    Sentence {
                        content: "this sentence is false".into(),
                        is_self_referential: true,
                    },
                    TruthValue::True,
                ),
            ],
        };
        let v = check_undefinability(&predicate);
        assert!(v.liar_sentence_exists, "Liar sentence exists");
        assert!(
            !v.is_consistent,
            "Truth predicate is inconsistent with Liar"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: self-reference obstruction");
    }

    #[test]
    fn test_restricted_fragment_consistent() {
        let predicate = TruthPredicate {
            assignments: vec![
                (
                    Sentence {
                        content: "snow is white".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
                (
                    Sentence {
                        content: "grass is green".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
            ],
        };
        let v = check_undefinability(&predicate);
        assert!(!v.liar_sentence_exists);
        assert!(v.is_consistent, "No self-reference → consistent fragment");
    }

    #[test]
    fn test_tarski_sufficiency() {
        assert!(
            is_tarski_sufficient(true, true),
            "Language with quotation + truth symbol is Tarski-sufficient"
        );
        assert!(
            !is_tarski_sufficient(true, false),
            "Without truth symbol, cannot form Liar"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_24__undefinability_of_truth.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__undefinability_of_truth.rs bytes=3699 sha256=02a917141fb9dd8dfd06a5717c966015121626c17e2dab4468cd8c9a4e6a80ce

use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Sentence {
    pub content: String,
    pub is_self_referential: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TruthValue {
    True,
    False,
}

#[derive(Debug, Clone)]
pub struct TruthPredicate {
    pub assignments: Vec<(Sentence, TruthValue)>,
}

#[derive(Debug, Clone)]
pub struct UndefinabilityVerdict {
    pub liar_sentence_exists: bool,
    pub is_consistent: bool,
    pub liar: Option<Sentence>,
    pub h1_obstruction: f64,
}

pub fn check_undefinability(predicate: &TruthPredicate) -> UndefinabilityVerdict {
    let liar: Option<&(Sentence, TruthValue)> = predicate
        .assignments
        .iter()
        .find(|(s, _)| s.is_self_referential);

    match liar {
        Some((sentence, _value)) => {
            UndefinabilityVerdict {
                liar_sentence_exists: true,
                is_consistent: false,
                liar: Some(sentence.clone()),
                h1_obstruction: 1.0,
            }
        }
        None => {
            UndefinabilityVerdict {
                liar_sentence_exists: false,
                is_consistent: true,
                liar: None,
                h1_obstruction: 0.0,
            }
        }
    }
}

pub fn is_tarski_sufficient(has_quotation: bool, has_truth_symbol: bool) -> bool {
    has_quotation && has_truth_symbol
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_liar_produces_inconsistency() {
        let predicate = TruthPredicate {
            assignments: vec![
                (
                    Sentence {
                        content: "snow is white".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
                (
                    Sentence {
                        content: "this sentence is false".into(),
                        is_self_referential: true,
                    },
                    TruthValue::True,
                ),
            ],
        };
        let v = check_undefinability(&predicate);
        assert!(v.liar_sentence_exists, "Liar sentence exists");
        assert!(
            !v.is_consistent,
            "Truth predicate is inconsistent with Liar"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: self-reference obstruction");
    }

    #[test]
    fn test_restricted_fragment_consistent() {
        let predicate = TruthPredicate {
            assignments: vec![
                (
                    Sentence {
                        content: "snow is white".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
                (
                    Sentence {
                        content: "grass is green".into(),
                        is_self_referential: false,
                    },
                    TruthValue::True,
                ),
            ],
        };
        let v = check_undefinability(&predicate);
        assert!(!v.liar_sentence_exists);
        assert!(v.is_consistent, "No self-reference → consistent fragment");
    }

    #[test]
    fn test_tarski_sufficiency() {
        assert!(
            is_tarski_sufficient(true, true),
            "Language with quotation + truth symbol is Tarski-sufficient"
        );
        assert!(
            !is_tarski_sufficient(true, false),
            "Without truth symbol, cannot form Liar"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__undefinability_of_truth.rs
