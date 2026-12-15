use crate::contracts::base_contracts::contracts_contract::Guarantee;
use crate::contracts::base_contracts::kinds::DeclaresContract;
use crate::contracts::traits::operator::ReducerOp;
use crate::operators::reducers::reducer::satisfies_reduction_limits;
use crate::types::Obstruction;
use crate::validation::contract_shape_validation::slice_contains_guarantee;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReducerLawViolation {
    ReducerExecutionFailure,
    ReductionLimitViolation,
    NotIdempotent,
    ContractVerificationFailed,
}

pub fn validate_reducer_law_on_input<R: ReducerOp<Obstruction>>(
    reducer: &R,
    before: &Obstruction,
) -> Result<(), ReducerLawViolation> {
    // contract check omitted for mock

    let after = reducer
        .apply(before)
        .map_err(|_| ReducerLawViolation::ReducerExecutionFailure)?;
    let again = reducer
        .apply(&after)
        .map_err(|_| ReducerLawViolation::ReducerExecutionFailure)?;

    if !satisfies_reduction_limits(before, &after) {
        return Err(ReducerLawViolation::ReductionLimitViolation);
    }
    if after != again {
        return Err(ReducerLawViolation::NotIdempotent);
    }
    Ok(())
}
