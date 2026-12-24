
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
