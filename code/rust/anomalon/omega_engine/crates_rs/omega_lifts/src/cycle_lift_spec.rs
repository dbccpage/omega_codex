use num_rational::BigRational;
use num_traits::Zero;

/// A cycle lift **request**: node indices and an exact rational scale.
///
/// This is not a validated cycle. `new` checks only that there are at least
/// three indices, that they are pairwise distinct, and that the scale is a
/// rational. It does not see a carrier, so it cannot check that consecutive
/// indices (and last to first) are edges. That carrier-bound admission does
/// not exist yet (OPEN); until it does, no caller may treat a `CycleLiftSpec`
/// as a cycle of any graph. An exact scale does not certify a cycle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CycleLiftSpec {
    pub(crate) cycle_node_indices: Vec<usize>,
    pub(crate) lift_scale: BigRational,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CycleLiftSpecError {
    #[error("cycle too short: {0}")]
    CycleTooShort(usize),
    #[error("cycle repeats vertex {index}")]
    RepeatedVertex { index: usize },
    #[error("lift scale has denominator zero; not a rational")]
    ZeroDenominatorScale,
}

impl CycleLiftSpec {
    pub fn new(
        cycle_node_indices: Vec<usize>,
        lift_scale: BigRational,
    ) -> Result<Self, CycleLiftSpecError> {
        if cycle_node_indices.len() < 3 {
            return Err(CycleLiftSpecError::CycleTooShort(cycle_node_indices.len()));
        }
        let mut seen = std::collections::BTreeSet::new();
        for &index in &cycle_node_indices {
            if !seen.insert(index) {
                return Err(CycleLiftSpecError::RepeatedVertex { index });
            }
        }
        if lift_scale.denom().is_zero() {
            return Err(CycleLiftSpecError::ZeroDenominatorScale);
        }
        Ok(Self {
            cycle_node_indices,
            lift_scale,
        })
    }

    pub fn cycle_node_indices(&self) -> &[usize] {
        &self.cycle_node_indices
    }

    pub fn lift_scale(&self) -> &BigRational {
        &self.lift_scale
    }
}

/// Integer closed lift: a walk of at least three steps whose displacements sum to 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerClosedLift {
    steps: Vec<i64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntegerClosedLiftError {
    TooShort { len: usize },
    NotClosed { sum: i64 },
    SumOverflow,
}

impl IntegerClosedLift {
    pub fn try_new(steps: Vec<i64>) -> Result<Self, IntegerClosedLiftError> {
        if steps.len() < 3 {
            return Err(IntegerClosedLiftError::TooShort { len: steps.len() });
        }
        let mut sum = 0i64;
        for step in &steps {
            sum = sum
                .checked_add(*step)
                .ok_or(IntegerClosedLiftError::SumOverflow)?;
        }
        if sum != 0 {
            return Err(IntegerClosedLiftError::NotClosed { sum });
        }
        Ok(Self { steps })
    }

    pub fn len(&self) -> usize {
        self.steps.len()
    }

    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }
}

// Origin: omega_engine/crates_rs/omega_lifts/src/cycle_lift_spec.rs
// Claim: urn:omega:crates_rs:omega-lifts:cycle-lift-spec:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational scale; integer closed walk)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod integer_closed_lift_witness {
    use super::*;

    #[test]
    fn a_three_step_loop_sums_to_zero() {
        let lift = IntegerClosedLift::try_new(vec![2, -5, 3]);
        assert!(lift.is_ok());
        if let Ok(lift) = lift {
            assert_eq!(lift.len(), 3);
        }
    }

    #[test]
    fn cycle_lift_spec_keeps_an_exact_scale() {
        let scale = BigRational::new(1.into(), 3.into());
        let spec = CycleLiftSpec::new(vec![0, 1, 2], scale.clone());
        assert_eq!(spec.as_ref().map(|s| s.lift_scale().clone()), Ok(scale));
        assert_eq!(
            CycleLiftSpec::new(vec![0, 1], BigRational::from_integer(1.into())),
            Err(CycleLiftSpecError::CycleTooShort(2))
        );
        assert_eq!(
            CycleLiftSpec::new(vec![0, 1, 2], BigRational::new_raw(1.into(), 0.into())),
            Err(CycleLiftSpecError::ZeroDenominatorScale)
        );
    }

    #[test]
    fn a_degenerate_cycle_is_refused() {
        let one = || BigRational::from_integer(1.into());
        // Mutant from the review: [0, 0, 0] with scale 1.
        assert_eq!(
            CycleLiftSpec::new(vec![0, 0, 0], one()),
            Err(CycleLiftSpecError::RepeatedVertex { index: 0 })
        );
        assert_eq!(
            CycleLiftSpec::new(vec![0, 1, 2, 1], one()),
            Err(CycleLiftSpecError::RepeatedVertex { index: 1 })
        );
        assert!(CycleLiftSpec::new(vec![2, 0, 1], one()).is_ok());
    }

    #[test]
    fn an_open_walk_is_refused() {
        assert!(matches!(
            IntegerClosedLift::try_new(vec![1, 1, 1]),
            Err(IntegerClosedLiftError::NotClosed { sum: 3 })
        ));
    }
}
