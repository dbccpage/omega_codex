// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l300__silence.rs bytes=4731 sha256=d3b2768d171f92867d6e0b3fdf2f611b7e73b54be1ad7662d0209d0accc8d350
//! # L300 — The Silence Operator
//!
//! "Wovon man nicht sprechen kann, darüber muss man schweigen."
//! "Whereof one cannot speak, thereof one must be silent." — Wittgenstein
//!
//! The Silence Operator S is the formal boundary of expressibility:
//! S(φ) = ⊥ if φ is not expressible in the current formal system.
//!
//! It unifies:
//! - Tarski's undefinability of truth (L267)
//! - Gödel's unprovability (L265)
//! - Turing's undecidability (L272)
//! - Penrose's uncomputability (L286)
//!
//! The operator S is itself inexpressible — it is the fixed point
//! of the expressibility boundary.
//!
//! ## Tower bridges
//! ```text
//! down → ALL of Tier 17 (the Horizons converge here)
//! up   → ∅ (there is nothing beyond Silence)
//! ```

use serde::{Deserialize, Serialize};

/// The expressibility status of a proposition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Expressibility {
    /// Can be stated and decided within the system.
    Expressible,
    /// Can be stated but not decided (Gödel sentence).
    Statable { decidable: bool },
    /// Cannot be stated in the formal language (Tarski).
    Inexpressible,
    /// The boundary itself: self-referential silence.
    Silence,
}

/// The Silence Operator: maps propositions to their expressibility status.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SilenceOperator {
    pub system_name: String,
    /// Gödel number of the system's axioms.
    pub system_complexity: usize,
}

impl SilenceOperator {
    pub fn new(system: &str, complexity: usize) -> Self {
        Self {
            system_name: system.to_string(),
            system_complexity: complexity,
        }
    }

    /// Apply the Silence Operator to a proposition.
    ///
    /// - If the proposition is about numbers → Expressible
    /// - If it's about provability → Statable (possibly undecidable)
    /// - If it's about truth → Inexpressible (Tarski)
    /// - If it's about Silence itself → Silence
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

    /// The expressibility limit: the maximum Kolmogorov complexity
    /// of statements the system can decide.
    pub fn expressibility_limit(&self) -> usize {
        self.system_complexity
    }

    /// Wittgenstein's ladder: after using the propositions of the
    /// Tractatus to reach understanding, one must throw away the ladder.
    ///
    /// Returns the "residue" — what remains after Silence.
    pub fn throw_away_ladder(&self) -> &'static str {
        "The mystical is not HOW the world is, but THAT it is."
    }
}

/// The meta-silence: can we express the Silence Operator itself?
///
/// By Tarski's theorem, no. The Silence Operator is the fixed point
/// of the hierarchy of inexpressibility.
pub fn meta_silence() -> Expressibility {
    Expressibility::Silence // Self-referential termination
}

/// The ℓ¹ expressibility norm: measures how far a system is from Silence.
///
/// ||S|| = Σ |{decidable statements at complexity n}| · 2^{-n}
///
/// This converges to a Chaitin-like constant.
pub fn expressibility_norm(system_complexity: usize) -> f64 {
    // This is analogous to Chaitin's Ω — uncomputable
    // We return the trivial lower bound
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l300__silence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__silence.rs bytes=2413 sha256=61a7a00c4bbace7f56818403b1eefb220aa1230dc9ba96d0154339add3ff7494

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__silence.rs
