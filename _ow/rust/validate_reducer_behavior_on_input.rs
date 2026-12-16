// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__validate_reducer_behavior_on_input.rs bytes=1665 sha256=2c9d259a233144ada8c14f8b180d3cad94313c9a57a76c854bc357a35228fe63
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__validate_reducer_behavior_on_input.rs
// --- begin source: omega_engine_v0.0.1__validation__validate_reducer_behavior_on_input.rs bytes=1222 sha256=078eb58cdf9204435f4dc6e1ac4f1562e1436ed1c32bbc10b8703d462edc0bbe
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
// --- end source: omega_engine_v0.0.1__validation__validate_reducer_behavior_on_input.rs
