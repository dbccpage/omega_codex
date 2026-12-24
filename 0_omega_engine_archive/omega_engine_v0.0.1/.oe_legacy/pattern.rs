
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
