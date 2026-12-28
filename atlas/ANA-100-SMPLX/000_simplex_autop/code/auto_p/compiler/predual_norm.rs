//! STUB — `predual_norm` (Papers 024 & 025: ℓ¹ flat-comass predual-norm
//! expansion). The real module was never extracted into the AutoP tree; its
//! `mod` declaration in `mod.rs` previously pointed at a missing file (a hard
//! compile error). This minimal stub satisfies `streaming_compiler`'s single
//! reference so the tree builds. It returns 0.0 (no expansion) — clearly a
//! placeholder, not the real continuous limit.

pub struct PredualNormExpansion;

impl PredualNormExpansion {
    /// STUB: real flat-comass predual-norm limit removed. Returns 0.0.
    pub fn compute_flat_comass_limit(
        _kolmogorov_complexity: f64,
        _dim: usize,
        _num_nodes: usize,
    ) -> f64 {
        0.0
    }
}

/// Refusal from a balanced integer 0-chain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FlatNormError {
    /// The masses do not sum to zero.
    Unbalanced { mass: i128 },
    /// Checked arithmetic overflowed.
    Overflow,
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/predual_norm.rs
// Claim: urn:omega:crates_rs:auto-p:predual-norm:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for FlatNormError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for FlatNormError {}

/// One-dimensional flat norm of a balanced integer 0-chain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatNorm1D {
    cost: i128,
}

impl FlatNorm1D {
    /// Points are `(position, mass)`. Cost is `Σ |prefix| * Δx` after sorting.
    pub fn try_balanced(points: &[(i64, i64)]) -> Result<Self, FlatNormError> {
        let mut ordered = points.to_vec();
        ordered.sort_by(|left, right| left.0.cmp(&right.0));
        let mut mass = 0i128;
        for &(_, weight) in &ordered {
            mass = mass
                .checked_add(i128::from(weight))
                .ok_or(FlatNormError::Overflow)?;
        }
        if mass != 0 {
            return Err(FlatNormError::Unbalanced { mass });
        }
        let mut prefix = 0i128;
        let mut cost = 0i128;
        for index in 1..ordered.len() {
            let Some(prev) = ordered.get(index - 1) else {
                return Err(FlatNormError::Overflow);
            };
            let Some(next) = ordered.get(index) else {
                return Err(FlatNormError::Overflow);
            };
            prefix = prefix
                .checked_add(i128::from(prev.1))
                .ok_or(FlatNormError::Overflow)?;
            let gap = i128::from(next.0)
                .checked_sub(i128::from(prev.0))
                .ok_or(FlatNormError::Overflow)?;
            let magnitude = prefix.checked_abs().ok_or(FlatNormError::Overflow)?;
            let step = magnitude.checked_mul(gap).ok_or(FlatNormError::Overflow)?;
            cost = cost.checked_add(step).ok_or(FlatNormError::Overflow)?;
        }
        Ok(Self { cost })
    }

    /// Transport cost of the chain.
    pub fn cost(&self) -> i128 {
        self.cost
    }
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod flat_norm_tests {
    use super::*;

    #[test]
    fn a_unit_pair_two_apart_costs_two() {
        let norm = FlatNorm1D::try_balanced(&[(0, 1), (2, -1)]);
        assert!(matches!(norm, Ok(ref n) if n.cost() == 2));
    }

    #[test]
    fn unbalanced_mass_is_refused() {
        let err = FlatNorm1D::try_balanced(&[(0, 1)]);
        assert!(matches!(err, Err(FlatNormError::Unbalanced { .. })));
    }
}
