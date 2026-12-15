use serde::{Deserialize, Serialize};

use crate::obstruction_engine::algebra::homological::graded_element::Parity;

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SignAccumulator {
    sign: Parity,
    pub(crate) odd_count: u32,
    swap_flips: u32,
}

impl SignAccumulator {
    pub fn new() -> Self {
        Self {
            sign: Parity::Even,
            odd_count: 0,
            swap_flips: 0,
        }
    }

    pub fn multiply(&mut self, parity: Parity) {
        if parity == Parity::Odd {
            self.odd_count += 1;
            self.sign = if self.odd_count % 2 == 0 {
                Parity::Even
            } else {
                Parity::Odd
            };
        }
    }

    pub fn record_swap(&mut self, p1: Parity, p2: Parity) {
        if p1 == Parity::Odd && p2 == Parity::Odd {
            self.sign = match self.sign {
                Parity::Even => Parity::Odd,
                Parity::Odd => Parity::Even,
            };
            self.swap_flips += 1;
        }
    }

    pub fn flip(&mut self) {
        self.sign = match self.sign {
            Parity::Even => Parity::Odd,
            Parity::Odd => Parity::Even,
        };
    }

    pub fn current_sign(&self) -> Parity {
        self.sign
    }

    pub fn current_parity(&self) -> Parity {
        if self.odd_count % 2 == 0 {
            Parity::Even
        } else {
            Parity::Odd
        }
    }

    pub fn compose(&self, other: &Self) -> Self {
        Self {
            sign: if self.sign == other.sign {
                Parity::Even
            } else {
                Parity::Odd
            },
            odd_count: self.odd_count + other.odd_count,
            swap_flips: self.swap_flips + other.swap_flips,
        }
    }

    pub fn odd_count(&self) -> u32 {
        self.odd_count
    }

    pub fn swap_flips(&self) -> u32 {
        self.swap_flips
    }

    pub fn reset(&mut self) {
        self.sign = Parity::Even;
        self.odd_count = 0;
        self.swap_flips = 0;
    }
}

impl Default for SignAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_accumulator_basic() {
        let mut acc = SignAccumulator::new();
        assert_eq!(acc.current_sign(), Parity::Even);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.flip();
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_sign_accumulator_multiply() {
        let mut acc = SignAccumulator::new();
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);
        assert_eq!(acc.current_parity(), Parity::Odd);

        acc.multiply(Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);

        acc.multiply(Parity::Even);
        assert_eq!(acc.current_sign(), Parity::Even);
        assert_eq!(acc.current_parity(), Parity::Even);
    }

    #[test]
    fn test_koszul_sign_rule() {
        let mut acc = SignAccumulator::new();

        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.record_swap(Parity::Even, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Odd);

        acc.record_swap(Parity::Odd, Parity::Odd);
        assert_eq!(acc.current_sign(), Parity::Even);
    }

    #[test]
    fn test_accumulator_compose() {
        let mut a = SignAccumulator::new();
        a.flip();

        let mut b = SignAccumulator::new();
        b.flip();

        let c = a.compose(&b);
        assert_eq!(c.current_sign(), Parity::Even);
    }
}
