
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
