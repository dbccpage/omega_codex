
use serde::{Deserialize, Serialize};

pub fn kolmogorov_upper_bound(x: &[u8]) -> usize {
    x.len() + 1 // The trivial program "print(x)" plus overhead
}

pub fn compressibility(x: &[u8]) -> f64 {
    if x.is_empty() {
        return 1.0;
    }
    let compressed_len = rle_length(x);
    compressed_len as f64 / x.len() as f64
}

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

pub fn is_likely_random(x: &[u8]) -> bool {
    compressibility(x) > 0.8
}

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

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChaitinOmega {
    pub known_bits: Vec<bool>,
    pub precision: usize,
}

impl ChaitinOmega {
    pub fn approximate(_max_program_len: usize, _max_steps: usize) -> f64 {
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
