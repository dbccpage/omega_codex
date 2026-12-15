// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092__moderncrypto.rs bytes=1265 sha256=404e4869296adcac26fe45c9ed6ce5b4b37ab43173ba47d2baa2544098a4a766
//! # L092 — Modern Cryptography
//! status: Coal
//! Lattice-based cryptography, zero-knowledge proofs, post-quantum security.
//! Tower: down → l037 (number theory), l044 (tensor over modules = lattices)
//! up → l108 (Omega Engine security layer)

/// Learning With Errors (LWE): the hardness assumption for post-quantum crypto.
/// Given (A, b=As+e) where A random, s secret, e small error — find s.
pub struct LWEProblem {
    pub n: usize,
    pub q: u64,
    pub error_bound: u64,
}
impl LWEProblem {
    pub fn is_hard_regime(&self) -> bool {
        self.q > self.n as u64 * self.error_bound
    }
    pub fn security_bits(&self) -> f64 {
        (self.n as f64) * (self.q as f64).log2() / 2.0
    }
}

/// Hash commitment: commit(m, r) = H(m ∥ r). Binding and hiding.
pub fn commitment_is_hiding(randomness_bits: u32) -> bool {
    randomness_bits >= 128
}
pub fn commitment_is_binding(collision_resistance_bits: u32) -> bool {
    collision_resistance_bits >= 128
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_lwe_hard() {
        let l = LWEProblem {
            n: 256,
            q: 2048,
            error_bound: 4,
        };
        assert!(l.is_hard_regime());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092__moderncrypto.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__moderncrypto.rs bytes=778 sha256=47c6c4192e95c38057a749a6fe06127a39d7099307eb8d57b101725f791d6efa

pub struct LWEProblem {
    pub n: usize,
    pub q: u64,
    pub error_bound: u64,
}
impl LWEProblem {
    pub fn is_hard_regime(&self) -> bool {
        self.q > self.n as u64 * self.error_bound
    }
    pub fn security_bits(&self) -> f64 {
        (self.n as f64) * (self.q as f64).log2() / 2.0
    }
}

pub fn commitment_is_hiding(randomness_bits: u32) -> bool {
    randomness_bits >= 128
}
pub fn commitment_is_binding(collision_resistance_bits: u32) -> bool {
    collision_resistance_bits >= 128
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_lwe_hard() {
        let l = LWEProblem {
            n: 256,
            q: 2048,
            error_bound: 4,
        };
        assert!(l.is_hard_regime());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__moderncrypto.rs
