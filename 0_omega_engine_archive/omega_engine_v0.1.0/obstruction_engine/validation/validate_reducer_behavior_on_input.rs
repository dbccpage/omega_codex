use crate::obstruction_engine::operators::reducers::reducer::{satisfies_reduction_limits, Reducer};
use crate::obstruction_engine::types::Obstruction;
use crate::obstruction_engine::contracts::base_contracts::kinds::DeclaresContract;
use crate::obstruction_engine::contracts::contracts_contract::Guarantee;
use crate::obstruction_engine::validation::contract_shape_validation::slice_contains_guarantee;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReducerLawViolation {
    ReducerExecutionFailure,
    ReductionLimitViolation,
    NotIdempotent,
    ContractVerificationFailed,
}

pub fn validate_reducer_law_on_input<R: Reducer + DeclaresContract>(
    reducer: &R,
    before: &Obstruction,
) -> Result<(), ReducerLawViolation> {
    let contract = &<R as DeclaresContract>::CONTRACT;

    if !slice_contains_guarantee(contract.guarantees, Guarantee::Deterministic)
        || !slice_contains_guarantee(contract.guarantees, Guarantee::Pure)
        || !slice_contains_guarantee(contract.guarantees, Guarantee::SameDomain)
        || !slice_contains_guarantee(contract.guarantees, Guarantee::Idempotent)
    {
        return Err(ReducerLawViolation::ContractVerificationFailed);
    }
    let after = reducer.apply(before.clone()).map_err(|_| ReducerLawViolation::ReducerExecutionFailure)?;
    let again = reducer.apply(after.clone()).map_err(|_| ReducerLawViolation::ReducerExecutionFailure)?;

    if !satisfies_reduction_limits(before, &after) {
        return Err(ReducerLawViolation::ReductionLimitViolation);
    }
    if after != again {
        return Err(ReducerLawViolation::NotIdempotent);
    }
    Ok(())
}
