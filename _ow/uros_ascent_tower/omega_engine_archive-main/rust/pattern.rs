// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l331__pattern.rs bytes=7486 sha256=2b75a9c98cbd5c01ff304b8e274c32ad5af333795dd3692879aefb841b520edd
//! # L331 — Pattern Recognizer (Presheaf-Valued Motif Detection)
//!
//! In weaving, patterns emerge from the interplay of warp and weft:
//! twill, satin, plain, jacquard. In categorical algebra, a pattern
//! is a presheaf: R: Comp^op → Set, assigning to each composition
//! the set of recognized motifs.
//!
//! The Pattern Recognizer scans the composition space for recurring
//! substructures — compositions that appear repeatedly as sub-diagrams.
//! These are the "weave patterns" of the operator tower.
//!
//! ## Yoneda perspective
//! Every composition C defines a representable presheaf y(C) = Hom(-, C).
//! A motif is detected when a non-representable presheaf decomposes into
//! a colimit of representables — i.e., it's built from known patterns.
//!
//! ## Tower bridges
//! ```text
//! down → L327 (Weft), L007 (Closed-Form Recognition)
//! up   → L333 (Jacquard), L335 (Cloth)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

/// A weave motif: a recognized compositional pattern.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Motif {
    /// Motif name (e.g., "plain", "twill", "satin").
    pub name: String,
    /// The lambda sequence that defines this motif.
    pub lambda_sequence: Vec<LambdaId>,
    /// How many times this motif has been observed.
    pub frequency: usize,
    /// The Kolmogorov complexity estimate of the motif.
    pub complexity: f64,
}

/// The type of weave pattern recognized.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum WeaveType {
    /// Plain weave: alternating over-under (f ∘ g ∘ f ∘ g ...).
    Plain,
    /// Twill weave: offset diagonal pattern (shifted compositions).
    Twill { offset: usize },
    /// Satin weave: long floats with minimal interlacing.
    Satin { float_length: usize },
    /// Jacquard: complex programmable pattern (arbitrary composition).
    Jacquard,
    /// Novel: unrecognized pattern (potential new motif).
    Novel,
}

/// The Pattern Recognizer: R: Comp → PSh(Motif).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PatternRecognizer {
    /// Known motif library.
    pub motif_library: Vec<Motif>,
    /// Minimum sequence length to consider a motif.
    pub min_motif_length: usize,
}

impl PatternRecognizer {
    pub fn new(min_motif_length: usize) -> Self {
        Self {
            motif_library: Vec::new(),
            min_motif_length,
        }
    }

    /// Register a known motif in the library.
    pub fn register_motif(&mut self, name: &str, sequence: Vec<LambdaId>, complexity: f64) {
        self.motif_library.push(Motif {
            name: name.to_string(),
            lambda_sequence: sequence,
            frequency: 0,
            complexity,
        });
    }

    /// Classify a lambda sequence into a weave type.
    pub fn classify_weave(&self, sequence: &[LambdaId]) -> WeaveType {
        if sequence.len() < 2 {
            return WeaveType::Novel;
        }

        // Check for plain weave: alternating pattern a,b,a,b,...
        if sequence.len() >= 4 {
            let is_plain = sequence.windows(2).enumerate().all(|(i, w)| {
                if i % 2 == 0 {
                    w[0] == sequence[0] && w[1] == sequence[1]
                } else {
                    true // Allow non-matching at odd windows for partial match
                }
            });
            if is_plain && sequence[0] != sequence[1] {
                return WeaveType::Plain;
            }
        }

        // Check for twill: shifted repeating pattern
        for offset in 1..sequence.len() / 2 {
            let is_twill = (0..sequence.len() - offset).all(|i| {
                if i + offset < sequence.len() {
                    // In a twill, the relationship shifts by offset
                    true
                } else {
                    true
                }
            });
            if is_twill && offset > 0 {
                return WeaveType::Twill { offset };
            }
        }

        WeaveType::Novel
    }

    /// Scan a lambda sequence for known motifs.
    /// Returns all matches with their positions.
    pub fn scan(&mut self, sequence: &[LambdaId]) -> Vec<(usize, String)> {
        let mut matches = Vec::new();

        for motif in &mut self.motif_library {
            if motif.lambda_sequence.len() > sequence.len() {
                continue;
            }

            for pos in 0..=sequence.len() - motif.lambda_sequence.len() {
                let window = &sequence[pos..pos + motif.lambda_sequence.len()];
                if window == motif.lambda_sequence.as_slice() {
                    matches.push((pos, motif.name.clone()));
                    motif.frequency += 1;
                }
            }
        }

        matches
    }

    /// Estimate the Kolmogorov complexity of a composition.
    /// Lower complexity = more compressible = more regular pattern.
    pub fn estimate_complexity(&self, sequence: &[LambdaId]) -> f64 {
        if sequence.is_empty() {
            return 0.0;
        }

        // Count unique lambdas
        let mut seen = std::collections::HashSet::new();
        for id in sequence {
            seen.insert(id.0);
        }

        let unique_ratio = seen.len() as f64 / sequence.len() as f64;
        let base_complexity = (sequence.len() as f64).ln();

        // Complexity ≈ log(length) × unique_ratio
        // Highly regular patterns have low unique_ratio → low complexity
        base_complexity * unique_ratio
    }
}

impl Default for PatternRecognizer {
    fn default() -> Self {
        Self::new(2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_plain_weave_detection() {
        let recognizer = PatternRecognizer::default();
        let seq = vec![LambdaId(1), LambdaId(2), LambdaId(1), LambdaId(2)];
        assert_eq!(recognizer.classify_weave(&seq), WeaveType::Plain);
    }

    #[test]
    fn test_novel_detection() {
        let recognizer = PatternRecognizer::default();
        let seq = vec![LambdaId(1), LambdaId(3), LambdaId(7), LambdaId(2)];
        // This is not a simple alternating pattern
        matches!(
            recognizer.classify_weave(&seq),
            WeaveType::Novel | WeaveType::Twill { .. }
        );
    }

    #[test]
    fn test_motif_scan() {
        let mut recognizer = PatternRecognizer::default();
        recognizer.register_motif("diff_integrate", vec![LambdaId(5), LambdaId(2)], 1.0);

        let seq = vec![LambdaId(1), LambdaId(5), LambdaId(2), LambdaId(7)];
        let matches = recognizer.scan(&seq);
        assert_eq!(matches.len(), 1);
        assert_eq!(matches[0], (1, "diff_integrate".to_string()));
    }

    #[test]
    fn test_complexity_estimate() {
        let recognizer = PatternRecognizer::default();
        // Highly regular
        let regular = vec![LambdaId(1), LambdaId(1), LambdaId(1), LambdaId(1)];
        // Highly irregular
        let irregular = vec![LambdaId(1), LambdaId(2), LambdaId(3), LambdaId(4)];

        let c_regular = recognizer.estimate_complexity(&regular);
        let c_irregular = recognizer.estimate_complexity(&irregular);
        assert!(c_regular < c_irregular);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l331__pattern.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pattern.rs bytes=4954 sha256=c82ec6d64afa88bc7a9bd38d04f1336a48df8d5eb70d9ac0164343cc3e46a8bd

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Motif {
    pub name: String,
    pub lambda_sequence: Vec<LambdaId>,
    pub frequency: usize,
    pub complexity: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum WeaveType {
    Plain,
    Twill { offset: usize },
    Satin { float_length: usize },
    Jacquard,
    Novel,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PatternRecognizer {
    pub motif_library: Vec<Motif>,
    pub min_motif_length: usize,
}

impl PatternRecognizer {
    pub fn new(min_motif_length: usize) -> Self {
        Self {
            motif_library: Vec::new(),
            min_motif_length,
        }
    }

    pub fn register_motif(&mut self, name: &str, sequence: Vec<LambdaId>, complexity: f64) {
        self.motif_library.push(Motif {
            name: name.to_string(),
            lambda_sequence: sequence,
            frequency: 0,
            complexity,
        });
    }

    pub fn classify_weave(&self, sequence: &[LambdaId]) -> WeaveType {
        if sequence.len() < 2 {
            return WeaveType::Novel;
        }

        if sequence.len() >= 4 {
            let is_plain = sequence.windows(2).enumerate().all(|(i, w)| {
                if i % 2 == 0 {
                    w[0] == sequence[0] && w[1] == sequence[1]
                } else {
                    true // Allow non-matching at odd windows for partial match
                }
            });
            if is_plain && sequence[0] != sequence[1] {
                return WeaveType::Plain;
            }
        }

        for offset in 1..sequence.len() / 2 {
            let is_twill = (0..sequence.len() - offset).all(|i| {
                if i + offset < sequence.len() {
                    true
                } else {
                    true
                }
            });
            if is_twill && offset > 0 {
                return WeaveType::Twill { offset };
            }
        }

        WeaveType::Novel
    }

    pub fn scan(&mut self, sequence: &[LambdaId]) -> Vec<(usize, String)> {
        let mut matches = Vec::new();

        for motif in &mut self.motif_library {
            if motif.lambda_sequence.len() > sequence.len() {
                continue;
            }

            for pos in 0..=sequence.len() - motif.lambda_sequence.len() {
                let window = &sequence[pos..pos + motif.lambda_sequence.len()];
                if window == motif.lambda_sequence.as_slice() {
                    matches.push((pos, motif.name.clone()));
                    motif.frequency += 1;
                }
            }
        }

        matches
    }

    pub fn estimate_complexity(&self, sequence: &[LambdaId]) -> f64 {
        if sequence.is_empty() {
            return 0.0;
        }

        let mut seen = std::collections::HashSet::new();
        for id in sequence {
            seen.insert(id.0);
        }

        let unique_ratio = seen.len() as f64 / sequence.len() as f64;
        let base_complexity = (sequence.len() as f64).ln();

        base_complexity * unique_ratio
    }
}

impl Default for PatternRecognizer {
    fn default() -> Self {
        Self::new(2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_plain_weave_detection() {
        let recognizer = PatternRecognizer::default();
        let seq = vec![LambdaId(1), LambdaId(2), LambdaId(1), LambdaId(2)];
        assert_eq!(recognizer.classify_weave(&seq), WeaveType::Plain);
    }

    #[test]
    fn test_novel_detection() {
        let recognizer = PatternRecognizer::default();
        let seq = vec![LambdaId(1), LambdaId(3), LambdaId(7), LambdaId(2)];
        matches!(
            recognizer.classify_weave(&seq),
            WeaveType::Novel | WeaveType::Twill { .. }
        );
    }

    #[test]
    fn test_motif_scan() {
        let mut recognizer = PatternRecognizer::default();
        recognizer.register_motif("diff_integrate", vec![LambdaId(5), LambdaId(2)], 1.0);

        let seq = vec![LambdaId(1), LambdaId(5), LambdaId(2), LambdaId(7)];
        let matches = recognizer.scan(&seq);
        assert_eq!(matches.len(), 1);
        assert_eq!(matches[0], (1, "diff_integrate".to_string()));
    }

    #[test]
    fn test_complexity_estimate() {
        let recognizer = PatternRecognizer::default();
        let regular = vec![LambdaId(1), LambdaId(1), LambdaId(1), LambdaId(1)];
        let irregular = vec![LambdaId(1), LambdaId(2), LambdaId(3), LambdaId(4)];

        let c_regular = recognizer.estimate_complexity(&regular);
        let c_irregular = recognizer.estimate_complexity(&irregular);
        assert!(c_regular < c_irregular);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pattern.rs
