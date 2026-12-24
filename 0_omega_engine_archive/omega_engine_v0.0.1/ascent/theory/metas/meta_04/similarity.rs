//! --- yaml
//! title: Similarity
//! file_name: similarity.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L122 — Primitive Similarity
//!
//! **Operator:** Cosine similarity between operator fingerprints.
//!
//! Each lambda has a fingerprint vector encoding its mathematical
//! properties (arity, degree, type tags as one-hot, tier). This operator
//! computes the cosine similarity between two fingerprints.
//!
//! ```text
//! similarity: (Fingerprint, Fingerprint) → f64 ∈ [-1, 1]
//! ```

use serde::{Deserialize, Serialize};

/// A fingerprint vector for a lambda operator.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Fingerprint {
    pub lambda_id: u32,
    pub features: Vec<f64>,
}

/// Compute cosine similarity between two fingerprint vectors.
///
/// cos(θ) = (a · b) / (‖a‖ · ‖b‖)
pub fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    if a.len() != b.len() || a.is_empty() {
        return 0.0;
    }

    let dot: f64 = a.iter().zip(b).map(|(x, y)| x * y).sum();
    let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
    let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();

    if norm_a < 1e-15 || norm_b < 1e-15 {
        return 0.0;
    }

    dot / (norm_a * norm_b)
}

/// Find the k most similar lambdas to a query fingerprint.
pub fn find_similar(query: &Fingerprint, candidates: &[Fingerprint], k: usize) -> Vec<(u32, f64)> {
    let mut scored: Vec<(u32, f64)> = candidates
        .iter()
        .filter(|c| c.lambda_id != query.lambda_id)
        .map(|c| (c.lambda_id, cosine_similarity(&query.features, &c.features)))
        .collect();

    scored.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
    scored.truncate(k);
    scored
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identical_vectors() {
        let sim = cosine_similarity(&[1.0, 2.0, 3.0], &[1.0, 2.0, 3.0]);
        assert!((sim - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_orthogonal_vectors() {
        let sim = cosine_similarity(&[1.0, 0.0], &[0.0, 1.0]);
        assert!(sim.abs() < 1e-10);
    }

    #[test]
    fn test_opposite_vectors() {
        let sim = cosine_similarity(&[1.0, 0.0], &[-1.0, 0.0]);
        assert!((sim + 1.0).abs() < 1e-10);
    }
}
