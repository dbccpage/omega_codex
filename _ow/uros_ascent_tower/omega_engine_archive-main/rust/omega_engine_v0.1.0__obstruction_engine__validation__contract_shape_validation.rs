use crate::obstruction_engine::contracts::contracts_contract::{
    Boundary, ContractDetails, ConversionSemantics, ContractInstance, Guarantee, Prohibition, SubjectKind,
};
use crate::obstruction_engine::contracts::base_contracts::kinds::{
    DeclaresContract, DeclaresSubjectKind, LambdaKind, ReducerKind, TransformKind,
};

pub const fn slice_contains_guarantee(xs: &[Guarantee], target: Guarantee) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if matches_guarantee(&xs[i], &target) {
            return true;
        }
        i += 1;
    }
    false
}

pub const fn slice_contains_prohibition(xs: &[Prohibition], target: Prohibition) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if matches_prohibition(&xs[i], &target) {
            return true;
        }
        i += 1;
    }
    false
}

const fn matches_guarantee(a: &Guarantee, b: &Guarantee) -> bool {
    // Direct equality check mapping for const fn
    match (a, b) {
        (Guarantee::Deterministic, Guarantee::Deterministic) => true,
        (Guarantee::Pure, Guarantee::Pure) => true,
        (Guarantee::ReadOnly, Guarantee::ReadOnly) => true,
        (Guarantee::SameDomain, Guarantee::SameDomain) => true,
        (Guarantee::PhiNonIncreasing, Guarantee::PhiNonIncreasing) => true,
        (Guarantee::Idempotent, Guarantee::Idempotent) => true,
        (Guarantee::BoundedComputation, Guarantee::BoundedComputation) => true,
        _ => false,
    }
}

const fn matches_prohibition(a: &Prohibition, b: &Prohibition) -> bool {
    // Direct equality check mapping for const fn
    match (a, b) {
        (Prohibition::NoSearch, Prohibition::NoSearch) => true,
        (Prohibition::NoMutation, Prohibition::NoMutation) => true,
        (Prohibition::NoHiddenState, Prohibition::NoHiddenState) => true,
        (Prohibition::NoRuntimeExecution, Prohibition::NoRuntimeExecution) => true,
        (Prohibition::NoExternalEffects, Prohibition::NoExternalEffects) => true,
        (Prohibition::NoHeuristics, Prohibition::NoHeuristics) => true,
        (Prohibition::NoTraversal, Prohibition::NoTraversal) => true,
        (Prohibition::NoOptimization, Prohibition::NoOptimization) => true,
        (Prohibition::NoOperatorSimulation, Prohibition::NoOperatorSimulation) => true,
        (Prohibition::NoImplicitCoercion, Prohibition::NoImplicitCoercion) => true,
        (Prohibition::NoPolicyInference, Prohibition::NoPolicyInference) => true,
        _ => false,
    }
}

pub const fn boundary_matches_kind(kind: SubjectKind, boundary: Boundary) -> bool {
    match kind {
        SubjectKind::Lambda => matches!(boundary, Boundary::DomainCodomain { .. }),
        SubjectKind::Reducer => matches!(boundary, Boundary::DomainCodomain { .. }),
        SubjectKind::Transform => matches!(boundary, Boundary::DomainCodomain { .. }),
        SubjectKind::Adapter => matches!(boundary, Boundary::SourceTarget { .. }),
        SubjectKind::AlgebraLaw => matches!(boundary, Boundary::Carrier { .. }),
        SubjectKind::BaseType => matches!(boundary, Boundary::None | Boundary::Domain { .. }),
        SubjectKind::Engine => true,
        SubjectKind::MetaRule => true,
        SubjectKind::AnalysisUnit => true,
    }
}

pub const fn contract_identity_is_present(c: &ContractInstance) -> bool {
    !c.id.is_empty() && !c.name.is_empty() && !c.implementation_ref.is_empty()
}

pub const fn admissibility_is_well_formed(c: &ContractInstance) -> bool {
    c.admissibility.explicit
        && c.admissibility.hidden_state_forbidden
        && c.admissibility.mixed_roles_forbidden
}

pub const fn details_match_kind(c: &ContractInstance) -> bool {
    match (&c.subject_kind, &c.details) {
        (SubjectKind::Adapter, ContractDetails::Adapter(_)) => true,
        (SubjectKind::AlgebraLaw, ContractDetails::Algebra(_)) => true,
        (SubjectKind::Transform, ContractDetails::Transform(_)) => true,
        (SubjectKind::Reducer, ContractDetails::Reducer(_)) => true,
        (SubjectKind::Lambda, ContractDetails::Lambda(_)) => true,
        (SubjectKind::Adapter, _) => false,
        (SubjectKind::AlgebraLaw, _) => false,
        (SubjectKind::Transform, _) => false,
        (SubjectKind::Reducer, _) => false,
        (SubjectKind::Lambda, _) => false,
        (_, ContractDetails::None) => true,
        _ => false,
    }
}

pub const fn validate_adapter_details(c: &ContractInstance) -> bool {
    let details = match &c.details {
        ContractDetails::Adapter(d) => d,
        _ => return false,
    };

    if !matches!(c.subject_kind, SubjectKind::Adapter) {
        return false;
    }

    if !matches!(c.boundary, Boundary::SourceTarget { .. }) {
        return false;
    }

    match details.semantics {
        ConversionSemantics::Preserving => {
            if details.semantic_basis.is_none() {
                return false;
            }
        }
        ConversionSemantics::Lossy => {
            if details.loss_profile.is_none() {
                return false;
            }
        }
        ConversionSemantics::Partial => {
            if details.domain_constraint.is_none() {
                return false;
            }
        }
    }

    true
}

pub const fn validate_algebra_details(c: &ContractInstance) -> bool {
    let details = match &c.details {
        ContractDetails::Algebra(d) => d,
        _ => return false,
    };

    if !matches!(c.subject_kind, SubjectKind::AlgebraLaw) {
        return false;
    }

    if !matches!(c.boundary, Boundary::Carrier { .. }) {
        return false;
    }

    if details.adapter_required_on_repr_change && !details.implicit_coercion_forbidden {
        return false;
    }

    true
}

pub const fn validate_transform_contract(c: &ContractInstance) -> bool {
    if !matches!(c.subject_kind, SubjectKind::Transform) {
        return false;
    }

    if !details_match_kind(c) {
        return false;
    }

    if !contract_identity_is_present(c) {
        return false;
    }

    if !boundary_matches_kind(c.subject_kind, c.boundary) {
        return false;
    }

    if !admissibility_is_well_formed(c) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::Deterministic) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::Pure) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::SameDomain) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoSearch) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoMutation) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoHiddenState) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoRuntimeExecution) {
        return false;
    }

    true
}

pub const fn validate_reducer_contract(c: &ContractInstance) -> bool {
    if !matches!(c.subject_kind, SubjectKind::Reducer) {
        return false;
    }

    if !details_match_kind(c) {
        return false;
    }

    if !contract_identity_is_present(c) {
        return false;
    }

    if !boundary_matches_kind(c.subject_kind, c.boundary) {
        return false;
    }

    if !admissibility_is_well_formed(c) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::Deterministic) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::Pure) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::SameDomain) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoSearch) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoMutation) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoHiddenState) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoRuntimeExecution) {
        return false;
    }

    true
}

pub const fn validate_lambda_contract(c: &ContractInstance) -> bool {
    if !matches!(c.subject_kind, SubjectKind::Lambda) {
        return false;
    }

    if !details_match_kind(c) {
        return false;
    }

    if !contract_identity_is_present(c) {
        return false;
    }

    if !boundary_matches_kind(c.subject_kind, c.boundary) {
        return false;
    }

    if !admissibility_is_well_formed(c) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::Deterministic) {
        return false;
    }

    if !slice_contains_guarantee(c.guarantees, Guarantee::Pure) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoSearch) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoMutation) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoHiddenState) {
        return false;
    }

    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoRuntimeExecution) {
        return false;
    }

    true
}

pub const fn validate_contract_instance(c: &ContractInstance) -> bool {
    match c.subject_kind {
        SubjectKind::Adapter => validate_adapter_details(c),
        SubjectKind::AlgebraLaw => validate_algebra_details(c),
        SubjectKind::Transform => validate_transform_contract(c),
        SubjectKind::Reducer => validate_reducer_contract(c),
        SubjectKind::Lambda => validate_lambda_contract(c),
        _ => true,
    }
}

pub trait ContractIsWellFormed:
    DeclaresContract + DeclaresSubjectKind
{
}

impl<T> ContractIsWellFormed for T
where
    T: DeclaresContract + DeclaresSubjectKind,
{
}

pub trait StrictTransformContract:
    TransformKind + DeclaresContract + ContractIsWellFormed
{
}

impl<T> StrictTransformContract for T
where
    T: TransformKind + DeclaresContract + ContractIsWellFormed,
{
}

pub trait StrictReducerContract:
    ReducerKind + DeclaresContract + ContractIsWellFormed
{
}

impl<T> StrictReducerContract for T
where
    T: ReducerKind + DeclaresContract + ContractIsWellFormed,
{
}

pub trait StrictLambdaContract:
    LambdaKind + DeclaresContract + ContractIsWellFormed
{
}

impl<T> StrictLambdaContract for T
where
    T: LambdaKind + DeclaresContract + ContractIsWellFormed,
{
}

#[macro_export]
macro_rules! enforce_contract_shape {
    ($type:ty) => {
        const _: () = {
            assert!(
                $crate::obstruction_engine::validation::contract_shape_validation::validate_contract_instance(&<$type as $crate::obstruction_engine::contracts::base_contracts::kinds::DeclaresContract>::CONTRACT),
                "Contract failed structural compile-time shape validation"
            );
        };
    };
}
