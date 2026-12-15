// Chain Arithmetic — homological/chain_arithmetic.rs
//
// Arithmetic operations over f64-coefficient chain types.
// WARNING: f64 is an approximate domain. Exact zero checks use epsilon tolerance.

use crate::obstruction_engine::types::{Chain0, Chain1, Chain2, Parity};

const CHAIN_EPSILON: f64 = 1e-12;

/// Approximate zero checking for f64-coefficient chains.
pub trait ApproxZero {
    fn is_approx_zero(&self, eps: f64) -> bool;
}

impl ApproxZero for Chain0 {
    fn is_approx_zero(&self, eps: f64) -> bool {
        self.coefficients().iter().all(|&c| c.abs() < eps)
    }
}

impl ApproxZero for Chain1 {
    fn is_approx_zero(&self, eps: f64) -> bool {
        self.coefficients().iter().all(|&c| c.abs() < eps)
    }
}

impl ApproxZero for Chain2 {
    fn is_approx_zero(&self, eps: f64) -> bool {
        self.coefficients().iter().all(|&c| c.abs() < eps)
    }
}

/// Degree parity of a chain determined by its type-level dimension.
pub trait ChainParity {
    fn parity(&self) -> Parity;
}

impl ChainParity for Chain0 {
    fn parity(&self) -> Parity {
        Parity::Even
    }
}

impl ChainParity for Chain1 {
    fn parity(&self) -> Parity {
        Parity::Odd
    }
}

impl ChainParity for Chain2 {
    fn parity(&self) -> Parity {
        Parity::Even
    }
}

/// Chain construction helpers.
pub fn zero_chain(dimension: usize) -> Chain0 {
    Chain0::new(vec![0.0; dimension])
}

pub fn basis_chain(dimension: usize, i: usize) -> Chain0 {
    let mut coeffs = vec![0.0; dimension];
    if i < dimension {
        coeffs[i] = 1.0;
    }
    Chain0::new(coeffs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chain_zero_builder_creates_all_zero_coefficients() {
        let z = zero_chain(5);
        assert!(z.is_approx_zero(CHAIN_EPSILON));
        assert_eq!(z.dimension(), 5);
    }

    #[test]
    fn chain_basis_builder_sets_exact_single_basis_entry() {
        let b = basis_chain(3, 1);
        assert!(!b.is_approx_zero(CHAIN_EPSILON));
        assert_eq!(b.coefficients()[0], 0.0);
        assert_eq!(b.coefficients()[1], 1.0);
        assert_eq!(b.coefficients()[2], 0.0);
    }

    #[test]
    fn chain_parity_even_dimension() {
        let c0 = Chain0::new(vec![1.0]);
        assert_eq!(c0.parity(), Parity::Even);

        let c2 = Chain2::new(vec![1.0]);
        assert_eq!(c2.parity(), Parity::Even);
    }

    #[test]
    fn chain_parity_odd_dimension() {
        let c1 = Chain1::new(vec![1.0]);
        assert_eq!(c1.parity(), Parity::Odd);
    }

    #[test]
    fn approx_zero_catches_near_zero_values() {
        let c = Chain0::new(vec![1e-15, -1e-14, 0.0]);
        assert!(c.is_approx_zero(CHAIN_EPSILON));
    }

    #[test]
    fn approx_zero_rejects_non_zero_values() {
        let c = Chain0::new(vec![0.0, 0.1, 0.0]);
        assert!(!c.is_approx_zero(CHAIN_EPSILON));
    }
}
