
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
