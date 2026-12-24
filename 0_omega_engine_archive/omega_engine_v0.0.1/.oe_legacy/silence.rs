
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Expressibility {
    Expressible,
    Statable { decidable: bool },
    Inexpressible,
    Silence,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SilenceOperator {
    pub system_name: String,
    pub system_complexity: usize,
}

impl SilenceOperator {
    pub fn new(system: &str, complexity: usize) -> Self {
        Self {
            system_name: system.to_string(),
            system_complexity: complexity,
        }
    }

    pub fn classify(
        &self,
        about_truth: bool,
        about_provability: bool,
        self_referential: bool,
    ) -> Expressibility {
        if self_referential && about_truth {
            return Expressibility::Silence; // The fixed point
        }
        if about_truth {
            return Expressibility::Inexpressible; // Tarski
        }
        if about_provability {
            return Expressibility::Statable {
                decidable: false, // Gödel: provability claims may be undecidable
            };
        }
        Expressibility::Expressible
    }

    pub fn expressibility_limit(&self) -> usize {
        self.system_complexity
    }

    pub fn throw_away_ladder(&self) -> &'static str {
        "The mystical is not HOW the world is, but THAT it is."
    }
}

pub fn meta_silence() -> Expressibility {
    Expressibility::Silence // Self-referential termination
}

pub fn expressibility_norm(system_complexity: usize) -> f64 {
    1.0 - (0.5_f64).powi(system_complexity as i32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_silence_on_truth() {
        let s = SilenceOperator::new("PA", 100);
        assert_eq!(
            s.classify(true, false, false),
            Expressibility::Inexpressible
        );
    }

    #[test]
    fn test_silence_on_self_reference() {
        let s = SilenceOperator::new("PA", 100);
        assert_eq!(s.classify(true, true, true), Expressibility::Silence);
    }

    #[test]
    fn test_meta_silence() {
        assert_eq!(meta_silence(), Expressibility::Silence);
    }

    #[test]
    fn test_expressibility_norm() {
        let norm = expressibility_norm(10);
        assert!(norm > 0.99); // Most things are expressible at high complexity
    }
}
