//! Deterministic integer stream from a seed. AuthorityEffect: None.
//!
//! Word `i` is the first eight bytes, little-endian, of
//! SHA-256(domain ‖ seed as u64 LE ‖ i as u64 LE). The stream is identical on
//! every platform and needs no external generator.
use sha2::{Digest, Sha256};

#[derive(Debug, Clone)]
pub struct SeedStream {
    domain: Vec<u8>,
    seed: u64,
    counter: u64,
}

impl SeedStream {
    pub fn new(seed: u64, domain: &str) -> Self {
        Self {
            domain: domain.as_bytes().to_vec(),
            seed,
            counter: 0,
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut hasher = Sha256::new();
        hasher.update(&self.domain);
        hasher.update(self.seed.to_le_bytes());
        hasher.update(self.counter.to_le_bytes());
        self.counter += 1;
        let digest = hasher.finalize();
        let mut word = [0u8; 8];
        word.copy_from_slice(&digest[..8]);
        u64::from_le_bytes(word)
    }

    /// Uniform in `0..n` by rejection sampling, so there is no modulo bias.
    /// `n == 0` returns 0.
    pub fn below(&mut self, n: u64) -> u64 {
        if n <= 1 {
            return 0;
        }
        let limit = (u64::MAX / n) * n;
        loop {
            let x = self.next_u64();
            if x < limit {
                return x % n;
            }
        }
    }

    pub fn bit(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }

    /// Fisher-Yates shuffle driven by the stream.
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = self.below(i as u64 + 1) as usize;
            items.swap(i, j);
        }
    }
}
