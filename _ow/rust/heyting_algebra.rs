// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l241__heyting_algebra.rs bytes=7290 sha256=fb979e998d49d0edf84342291b695de3d0476d175815f5c21aeab772fb55b186
//! # L241 — Heyting Algebra — lattice with relative pseudocomplement (bridge → L033)
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Heyting Algebra — lattice with relative pseudocomplement (bridge → L033) — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L241Core {
    pub name: String,
}

impl L241Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l241_exists() {
        let core = L241Core::new("test");
        assert!(!core.name.is_empty());
    }
}

// ============================================================
// Automining & AST Checking (Merged from Compiler)
// ============================================================
/// A violation of intuitionistic logic detected in a proof statement.
#[derive(Debug, Clone, PartialEq)]
pub struct HeytingViolation {
    /// Name of the declaration containing the violation
    pub declaration_name: String,
    /// Name of the proof containing the violation
    pub proof_name: String,
    /// The specific violation type
    pub violation: ViolationType,
    /// The offending text fragment
    pub evidence: String,
    /// Source span (byte offset range)
    pub span: std::ops::Range<usize>,
}

/// Types of classical logic violations.
#[derive(Debug, Clone, PartialEq)]
pub enum ViolationType {
    /// Law of Excluded Middle: P ∨ ¬P
    /// This asserts that every proposition is decidable, which is
    /// FALSE in intuitionistic logic (the foundation of topos theory).
    LawOfExcludedMiddle,
    /// Double Negation Elimination: ¬¬P → P
    /// Allows recovering a proof from the absence of a refutation,
    /// which is NOT valid constructively.
    DoubleNegationElimination,
    /// Using `decidable` without explicit proof of decidability.
    /// In Heyting logic, decidability is itself a proposition that
    /// must be proved, not assumed.
    UnprovenDecidability,
    /// Using classical `em` (excluded middle) tactic or axiom.
    ClassicalAxiomUsage,
}

impl std::fmt::Display for ViolationType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ViolationType::LawOfExcludedMiddle => {
                write!(f, "Law of Excluded Middle (P ∨ ¬P)")
            }
            ViolationType::DoubleNegationElimination => {
                write!(f, "Double Negation Elimination (¬¬P → P)")
            }
            ViolationType::UnprovenDecidability => {
                write!(f, "Unproven Decidability assumption")
            }
            ViolationType::ClassicalAxiomUsage => {
                write!(f, "Classical axiom usage (em/byContradiction)")
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Pattern Detection
// ---------------------------------------------------------------------------

/// Classical logic patterns that violate intuitionistic constraints.
/// These are matched against proof statement text (case-insensitive).
const LEM_PATTERNS: &[&str] = &[
    "excluded_middle",
    "excluded middle",
    "em ",
    "Classical.em",
    "P ∨ ¬P",
    "P | not P",
    "p ∨ ¬p",
    "or_not",
    "dec_em",
    "Classical.choice",
];

const DNE_PATTERNS: &[&str] = &[
    "double_negation",
    "double negation",
    "¬¬",
    "not_not",
    "not not",
    "byContradiction",
    "by_contradiction",
    "Classical.byContradiction",
    "absurd",
    "raa ", // reductio ad absurdum
];

const CLASSICAL_AXIOM_PATTERNS: &[&str] = &[
    "Classical.em",
    "Classical.choice",
    "Classical.propDecidable",
    "Decidable.decide",
    "axiom_of_choice",
];

const UNPROVEN_DECIDABILITY_PATTERNS: &[&str] = &["decidable", "Decidable"];

/// Scan a proof statement for Heyting violations.
///
/// Returns all violations found in the statement text.
pub fn scan_proof_statement(
    decl_name: &str,
    proof_name: &str,
    statement: &str,
    span: &std::ops::Range<usize>,
) -> Vec<HeytingViolation> {
    let mut violations = Vec::new();
    let lower = statement.to_lowercase();

    // Check LEM patterns
    for pattern in LEM_PATTERNS {
        if lower.contains(&pattern.to_lowercase()) {
            violations.push(HeytingViolation {
                declaration_name: decl_name.to_string(),
                proof_name: proof_name.to_string(),
                violation: ViolationType::LawOfExcludedMiddle,
                evidence: format!("Found '{}' in proof statement", pattern),
                span: span.clone(),
            });
            break; // One LEM violation per proof is sufficient
        }
    }

    // Check DNE patterns
    for pattern in DNE_PATTERNS {
        if lower.contains(&pattern.to_lowercase()) {
            violations.push(HeytingViolation {
                declaration_name: decl_name.to_string(),
                proof_name: proof_name.to_string(),
                violation: ViolationType::DoubleNegationElimination,
                evidence: format!("Found '{}' in proof statement", pattern),
                span: span.clone(),
            });
            break;
        }
    }

    // Check classical axiom patterns
    for pattern in CLASSICAL_AXIOM_PATTERNS {
        if statement.contains(pattern) {
            violations.push(HeytingViolation {
                declaration_name: decl_name.to_string(),
                proof_name: proof_name.to_string(),
                violation: ViolationType::ClassicalAxiomUsage,
                evidence: format!("Found '{}' in proof statement", pattern),
                span: span.clone(),
            });
            break;
        }
    }

    // Check unproven decidability (only if not already using a proper proof)
    // Skip if the proof itself IS a decidability proof (e.g., "decidability_of_eq")
    if !proof_name.to_lowercase().contains("decidab") {
        for pattern in UNPROVEN_DECIDABILITY_PATTERNS {
            if statement.contains(pattern) {
                // Only flag if it looks like an assumption, not a theorem
                let context = &lower;
                let is_proving_decidability = context.contains("theorem")
                    || context.contains("lemma")
                    || context.contains("instance");
                if !is_proving_decidability {
                    violations.push(HeytingViolation {
                        declaration_name: decl_name.to_string(),
                        proof_name: proof_name.to_string(),
                        violation: ViolationType::UnprovenDecidability,
                        evidence: format!("Found '{}' without decidability proof", pattern),
                        span: span.clone(),
                    });
                    break;
                }
            }
        }
    }

    violations
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l241__heyting_algebra.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__heyting_algebra.rs bytes=5041 sha256=955cf4af9fb31acc21036bc1427108626f01346345756df91d63ef4cefd7aad5

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L241Core {
    pub name: String,
}

impl L241Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l241_exists() {
        let core = L241Core::new("test");
        assert!(!core.name.is_empty());
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct HeytingViolation {
    pub declaration_name: String,
    pub proof_name: String,
    pub violation: ViolationType,
    pub evidence: String,
    pub span: std::ops::Range<usize>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ViolationType {
    LawOfExcludedMiddle,
    DoubleNegationElimination,
    UnprovenDecidability,
    ClassicalAxiomUsage,
}

impl std::fmt::Display for ViolationType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ViolationType::LawOfExcludedMiddle => {
                write!(f, "Law of Excluded Middle (P ∨ ¬P)")
            }
            ViolationType::DoubleNegationElimination => {
                write!(f, "Double Negation Elimination (¬¬P → P)")
            }
            ViolationType::UnprovenDecidability => {
                write!(f, "Unproven Decidability assumption")
            }
            ViolationType::ClassicalAxiomUsage => {
                write!(f, "Classical axiom usage (em/byContradiction)")
            }
        }
    }
}

const LEM_PATTERNS: &[&str] = &[
    "excluded_middle",
    "excluded middle",
    "em ",
    "Classical.em",
    "P ∨ ¬P",
    "P | not P",
    "p ∨ ¬p",
    "or_not",
    "dec_em",
    "Classical.choice",
];

const DNE_PATTERNS: &[&str] = &[
    "double_negation",
    "double negation",
    "¬¬",
    "not_not",
    "not not",
    "byContradiction",
    "by_contradiction",
    "Classical.byContradiction",
    "absurd",
    "raa ", // reductio ad absurdum
];

const CLASSICAL_AXIOM_PATTERNS: &[&str] = &[
    "Classical.em",
    "Classical.choice",
    "Classical.propDecidable",
    "Decidable.decide",
    "axiom_of_choice",
];

const UNPROVEN_DECIDABILITY_PATTERNS: &[&str] = &["decidable", "Decidable"];

pub fn scan_proof_statement(
    decl_name: &str,
    proof_name: &str,
    statement: &str,
    span: &std::ops::Range<usize>,
) -> Vec<HeytingViolation> {
    let mut violations = Vec::new();
    let lower = statement.to_lowercase();

    for pattern in LEM_PATTERNS {
        if lower.contains(&pattern.to_lowercase()) {
            violations.push(HeytingViolation {
                declaration_name: decl_name.to_string(),
                proof_name: proof_name.to_string(),
                violation: ViolationType::LawOfExcludedMiddle,
                evidence: format!("Found '{}' in proof statement", pattern),
                span: span.clone(),
            });
            break; // One LEM violation per proof is sufficient
        }
    }

    for pattern in DNE_PATTERNS {
        if lower.contains(&pattern.to_lowercase()) {
            violations.push(HeytingViolation {
                declaration_name: decl_name.to_string(),
                proof_name: proof_name.to_string(),
                violation: ViolationType::DoubleNegationElimination,
                evidence: format!("Found '{}' in proof statement", pattern),
                span: span.clone(),
            });
            break;
        }
    }

    for pattern in CLASSICAL_AXIOM_PATTERNS {
        if statement.contains(pattern) {
            violations.push(HeytingViolation {
                declaration_name: decl_name.to_string(),
                proof_name: proof_name.to_string(),
                violation: ViolationType::ClassicalAxiomUsage,
                evidence: format!("Found '{}' in proof statement", pattern),
                span: span.clone(),
            });
            break;
        }
    }

    if !proof_name.to_lowercase().contains("decidab") {
        for pattern in UNPROVEN_DECIDABILITY_PATTERNS {
            if statement.contains(pattern) {
                let context = &lower;
                let is_proving_decidability = context.contains("theorem")
                    || context.contains("lemma")
                    || context.contains("instance");
                if !is_proving_decidability {
                    violations.push(HeytingViolation {
                        declaration_name: decl_name.to_string(),
                        proof_name: proof_name.to_string(),
                        violation: ViolationType::UnprovenDecidability,
                        evidence: format!("Found '{}' without decidability proof", pattern),
                        span: span.clone(),
                    });
                    break;
                }
            }
        }
    }

    violations
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__heyting_algebra.rs
