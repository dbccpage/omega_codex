//! # L275 — Kolmogorov Complexity
//!
//! K(x) = the length of the shortest program that produces x.
//!
//! Key properties:
//! - K is uncomputable (reduces to halting problem)
//! - K(x) ≤ |x| + c (every string has a trivial description)
//! - Random strings: K(x) ≥ |x| (incompressible)
//! - Invariance theorem: K_U(x) = K_V(x) + O(1) for UTMs U, V
//!
//! ## Tower bridges
//! ```text
//! down → L271 (Turing machines), L272 (halting: K is uncomputable)
//! up   → L276 (Busy Beaver: fastest-growing uncomputable function)
//! ```

use serde::{Deserialize, Serialize};

/// Upper bound on Kolmogorov complexity.
///
/// K(x) ≤ |x| + c for some constant c depending on the UTM.
pub fn kolmogorov_upper_bound(x: &[u8]) -> usize {
    x.len() + 1 // The trivial program "print(x)" plus overhead
}

/// Estimate compressibility: ratio of compressed to original length.
///
/// Uses a simple run-length encoding as a proxy.
pub fn compressibility(x: &[u8]) -> f64 {
    if x.is_empty() {
        return 1.0;
    }
    let compressed_len = rle_length(x);
    compressed_len as f64 / x.len() as f64
}

/// Run-length encoding length.
fn rle_length(x: &[u8]) -> usize {
    if x.is_empty() {
        return 0;
    }
    let mut len = 0;
    let mut i = 0;
    while i < x.len() {
        let ch = x[i];
        let mut j = i + 1;
        while j < x.len() && x[j] == ch {
            j += 1;
        }
        len += 1; // count + symbol
        i = j;
    }
    len
}

/// Check if a string is likely random (incompressible).
///
/// A string x is "random" if K(x) ≈ |x|.
/// Since K is uncomputable, we use compressibility as a heuristic.
pub fn is_likely_random(x: &[u8]) -> bool {
    compressibility(x) > 0.8
}

/// The information distance between two strings.
///
/// d(x, y) = max(K(x|y), K(y|x)) / max(K(x), K(y))
///
/// Approximated using compressed lengths.
pub fn normalized_information_distance(x: &[u8], y: &[u8]) -> f64 {
    let kx = compressibility(x) * x.len() as f64;
    let ky = compressibility(y) * y.len() as f64;
    let mut xy = x.to_vec();
    xy.extend_from_slice(y);
    let kxy = compressibility(&xy) * xy.len() as f64;
    let max_k = kx.max(ky);
    if max_k == 0.0 {
        return 0.0;
    }
    (kxy - kx.min(ky)) / max_k
}

/// Chaitin's constant Ω: the halting probability.
///
/// Ω = Σ 2^{-|p|} for all p that halt.
///
/// Ω is real-valued, computable to n bits requires solving n instances
/// of the halting problem. Each bit of Ω encodes a solution.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChaitinOmega {
    /// Known bits of Ω (from below).
    pub known_bits: Vec<bool>,
    /// How many bits are known.
    pub precision: usize,
}

impl ChaitinOmega {
    /// Approximate Ω from below using bounded computation.
    pub fn approximate(_max_program_len: usize, _max_steps: usize) -> f64 {
        // In reality, this would enumerate all programs ≤ max_program_len
        // and sum 2^{-|p|} for those that halt within max_steps.
        // Here we return a known lower bound.
        0.0 // Ω is uncomputable — this is the best we can return
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compressibility_repetitive() {
        let x = vec![1u8; 100]; // Very repetitive
        assert!(compressibility(&x) < 0.5);
    }

    #[test]
    fn test_compressibility_random() {
        let x: Vec<u8> = (0..100).map(|i| ((i * 37 + 13) % 256) as u8).collect();
        assert!(compressibility(&x) > 0.5);
    }

    #[test]
    fn test_upper_bound() {
        let x = b"hello world";
        assert!(kolmogorov_upper_bound(x) >= x.len());
    }
}
