// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l265__first_incompleteness.rs bytes=3617 sha256=837f65c2eba28bd389b8b4d2c70884391b2e0acd956c98933f27eb3cb2a292b8
//! # L265 — Gödel's First Incompleteness Theorem
//!
//! For any consistent, recursively axiomatizable theory T containing
//! Robinson arithmetic Q:
//!
//! There exists a sentence G such that:
//! - T ⊬ G    (G is not provable in T)
//! - T ⊬ ¬G   (¬G is not provable in T)
//!
//! G says "I am not provable in T" via the diagonal lemma.
//!
//! ## Tower bridges
//! ```text
//! down → L261 (Gödel numbering), L264 (fixed point lemma)
//! up   → L266 (second incompleteness), L272 (halting: incompleteness ↔ undecidability)
//! ```

use serde::{Deserialize, Serialize};

/// The status of a sentence with respect to a theory.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum SentenceStatus {
    /// Provable: T ⊢ φ.
    Provable,
    /// Refutable: T ⊢ ¬φ.
    Refutable,
    /// Independent: T ⊬ φ and T ⊬ ¬φ.
    Independent,
    /// Undecidable (computationally, not logically).
    Undecidable,
}

/// A formal theory descriptor.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Theory {
    pub name: String,
    pub consistent: bool,
    pub recursively_axiomatizable: bool,
    pub contains_robinson: bool,
}

/// The Gödel sentence for a theory.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GoedelSentence {
    pub theory: String,
    pub status: SentenceStatus,
    pub self_referential: bool,
}

impl Theory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            consistent: true,
            recursively_axiomatizable: true,
            contains_robinson: true,
        }
    }

    /// Peano Arithmetic.
    pub fn pa() -> Self {
        Self::new("PA")
    }

    /// Zermelo-Fraenkel set theory.
    pub fn zfc() -> Self {
        Self::new("ZFC")
    }

    /// Check if the first incompleteness theorem applies.
    pub fn incompleteness_applies(&self) -> bool {
        self.consistent && self.recursively_axiomatizable && self.contains_robinson
    }

    /// Construct the Gödel sentence G for this theory.
    ///
    /// G ≡ ¬Prov_T(⌜G⌝)
    /// "I am not provable in T"
    pub fn goedel_sentence(&self) -> GoedelSentence {
        GoedelSentence {
            theory: self.name.clone(),
            status: if self.incompleteness_applies() {
                SentenceStatus::Independent
            } else {
                SentenceStatus::Undecidable
            },
            self_referential: true,
        }
    }
}

/// The incompleteness degree: how many independent sentences exist.
///
/// For any ω-consistent theory T ⊇ Q, there are continuum-many
/// independent sentences. This returns a lower bound.
pub fn incompleteness_degree(theory: &Theory) -> &'static str {
    if theory.incompleteness_applies() {
        "2^ℵ₀ (continuum-many independent sentences)"
    } else {
        "unknown"
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pa_is_incomplete() {
        let pa = Theory::pa();
        assert!(pa.incompleteness_applies());
        let g = pa.goedel_sentence();
        assert_eq!(g.status, SentenceStatus::Independent);
        assert!(g.self_referential);
    }

    #[test]
    fn test_zfc_is_incomplete() {
        let zfc = Theory::zfc();
        assert!(zfc.incompleteness_applies());
    }

    #[test]
    fn test_inconsistent_theory() {
        let mut t = Theory::new("Bad");
        t.consistent = false;
        assert!(!t.incompleteness_applies());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l265__first_incompleteness.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__first_incompleteness.rs bytes=2301 sha256=7504f79d83331817fa6ad143b12f4304d522d1d63fc40f51d90cb9014a59e03b

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum SentenceStatus {
    Provable,
    Refutable,
    Independent,
    Undecidable,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Theory {
    pub name: String,
    pub consistent: bool,
    pub recursively_axiomatizable: bool,
    pub contains_robinson: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GoedelSentence {
    pub theory: String,
    pub status: SentenceStatus,
    pub self_referential: bool,
}

impl Theory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            consistent: true,
            recursively_axiomatizable: true,
            contains_robinson: true,
        }
    }

    pub fn pa() -> Self {
        Self::new("PA")
    }

    pub fn zfc() -> Self {
        Self::new("ZFC")
    }

    pub fn incompleteness_applies(&self) -> bool {
        self.consistent && self.recursively_axiomatizable && self.contains_robinson
    }

    pub fn goedel_sentence(&self) -> GoedelSentence {
        GoedelSentence {
            theory: self.name.clone(),
            status: if self.incompleteness_applies() {
                SentenceStatus::Independent
            } else {
                SentenceStatus::Undecidable
            },
            self_referential: true,
        }
    }
}

pub fn incompleteness_degree(theory: &Theory) -> &'static str {
    if theory.incompleteness_applies() {
        "2^ℵ₀ (continuum-many independent sentences)"
    } else {
        "unknown"
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pa_is_incomplete() {
        let pa = Theory::pa();
        assert!(pa.incompleteness_applies());
        let g = pa.goedel_sentence();
        assert_eq!(g.status, SentenceStatus::Independent);
        assert!(g.self_referential);
    }

    #[test]
    fn test_zfc_is_incomplete() {
        let zfc = Theory::zfc();
        assert!(zfc.incompleteness_applies());
    }

    #[test]
    fn test_inconsistent_theory() {
        let mut t = Theory::new("Bad");
        t.consistent = false;
        assert!(!t.incompleteness_applies());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__first_incompleteness.rs
