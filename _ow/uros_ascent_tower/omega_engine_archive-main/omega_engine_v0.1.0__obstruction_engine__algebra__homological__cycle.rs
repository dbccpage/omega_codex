use crate::obstruction_engine::types::{Chain0, Chain1, Cycle1};

use super::chain_arithmetic::ApproxZero;

/// Promote a verified 1-chain into a `Cycle1`.
///
/// The caller supplies the already-computed boundary coefficients. This keeps
/// the helper algebra-local without depending on any removed differential API.
pub fn try_cycle1_from_chain(
    chain: Chain1,
    boundary_coefficients: &[f64],
    eps: f64,
) -> Option<Cycle1> {
    let boundary = Chain0::new(boundary_coefficients.to_vec());
    boundary
        .is_approx_zero(eps)
        .then(|| Cycle1::from_verified(chain))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_cycle_when_boundary_is_zero() {
        let chain = Chain1::new(vec![1.0, -1.0, 0.0]);
        let cycle = try_cycle1_from_chain(chain.clone(), &[0.0, 0.0], 1e-12).unwrap();
        assert_eq!(cycle.into_chain(), chain);
    }

    #[test]
    fn rejects_nonzero_boundary() {
        let chain = Chain1::new(vec![1.0]);
        assert!(try_cycle1_from_chain(chain, &[1.0], 1e-12).is_none());
    }
}
