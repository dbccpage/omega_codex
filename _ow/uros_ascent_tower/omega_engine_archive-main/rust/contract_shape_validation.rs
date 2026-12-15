// --- begin source: omega_engine_v0.0.1__validation__contract_shape_validation.rs bytes=18196 sha256=db9690b7b4a717a63539c4d399bb1731e67a880a52a8b1e2256375a08dae5c23
use crate::contracts::base_contracts::binding::DeclaresKind;
use crate::contracts::base_contracts::contracts_contract::{
    Boundary, ContractDetails, ContractInstance, ConversionSemantics, GeneratedContractMetadata,
    Guarantee, Prohibition, SubjectKind,
};
use crate::contracts::base_contracts::kinds::{
    AnalysisUnitKind, EngineKind, LambdaKind, MetaKind, ReducerKind, TransformKind,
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
        SubjectKind::BaseType => matches!(
            boundary,
            Boundary::UbiquitousSheaf | Boundary::Domain { .. }
        ),
        SubjectKind::Engine => true,
        SubjectKind::MetaRule => true,
        SubjectKind::AnalysisUnit => true,
        SubjectKind::Pipeline => true,
        SubjectKind::Runtime => true,
        SubjectKind::PolicyArtifact => true,
        SubjectKind::ActionExecutor => true,
        SubjectKind::ValidationUnit => true,
        SubjectKind::Validation => true,
        SubjectKind::TraceArtifact => true,
    }
}

pub const fn contract_identity_is_present(c: &ContractInstance) -> bool {
    !c.id.is_empty() && !c.name.is_empty()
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
        (SubjectKind::Engine, ContractDetails::None) => true,
        (SubjectKind::MetaRule, ContractDetails::None) => true,
        (SubjectKind::AnalysisUnit, ContractDetails::None) => true,
        (SubjectKind::BaseType, ContractDetails::None) => true,
        (SubjectKind::Pipeline, ContractDetails::None) => true,
        (SubjectKind::Runtime, ContractDetails::None) => true,
        (SubjectKind::PolicyArtifact, ContractDetails::None) => true,
        (SubjectKind::ActionExecutor, ContractDetails::None) => true,
        (SubjectKind::ValidationUnit, ContractDetails::None) => true,
        (SubjectKind::Validation, ContractDetails::None) => true,
        (SubjectKind::TraceArtifact, ContractDetails::None) => true,
        (SubjectKind::Adapter, _) => false,
        (SubjectKind::AlgebraLaw, _) => false,
        (SubjectKind::Transform, _) => false,
        (SubjectKind::Reducer, _) => false,
        (SubjectKind::Lambda, _) => false,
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
    let _details = match &c.details {
        ContractDetails::Algebra(d) => d,
        _ => return false,
    };

    if !matches!(c.subject_kind, SubjectKind::AlgebraLaw) {
        return false;
    }

    if !matches!(c.boundary, Boundary::Carrier { .. }) {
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

pub const fn validate_engine_contract(c: &ContractInstance) -> bool {
    if !matches!(c.subject_kind, SubjectKind::Engine) {
        return false;
    }
    if !contract_identity_is_present(c) {
        return false;
    }
    if !slice_contains_guarantee(c.guarantees, Guarantee::PhiNonIncreasing) {
        return false;
    }
    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoExternalEffects) {
        return false;
    }
    match c.boundary {
        Boundary::UbiquitousSheaf | Boundary::Domain { .. } | Boundary::DomainCodomain { .. } => {}
        _ => return false,
    }
    true
}

pub const fn validate_meta_rule_contract(c: &ContractInstance) -> bool {
    if !matches!(c.subject_kind, SubjectKind::MetaRule) {
        return false;
    }
    if !contract_identity_is_present(c) {
        return false;
    }
    if c.witnesses.is_empty() {
        return false;
    }
    if !matches!(c.boundary, Boundary::UbiquitousSheaf) {
        return false;
    }
    true
}

pub const fn validate_analysis_unit_contract(c: &ContractInstance) -> bool {
    if !matches!(c.subject_kind, SubjectKind::AnalysisUnit) {
        return false;
    }
    if !contract_identity_is_present(c) {
        return false;
    }
    if !slice_contains_guarantee(c.guarantees, Guarantee::ReadOnly) {
        return false;
    }
    if !slice_contains_prohibition(c.prohibitions, Prohibition::NoMutation) {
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
        SubjectKind::Engine => validate_engine_contract(c),
        SubjectKind::MetaRule => validate_meta_rule_contract(c),
        SubjectKind::AnalysisUnit => validate_analysis_unit_contract(c),
        _ => true,
    }
}

pub trait ContractIsWellFormed: GeneratedContractMetadata + DeclaresKind {}

impl<T> ContractIsWellFormed for T where T: GeneratedContractMetadata + DeclaresKind {}

pub trait StrictTransformContract:
    TransformKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

impl<T> StrictTransformContract for T where
    T: TransformKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

pub trait StrictReducerContract:
    ReducerKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

impl<T> StrictReducerContract for T where
    T: ReducerKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

pub trait StrictLambdaContract:
    LambdaKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

impl<T> StrictLambdaContract for T where
    T: LambdaKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

pub trait StrictEngineContract:
    EngineKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

impl<T> StrictEngineContract for T where
    T: EngineKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

pub trait StrictMetaRuleContract:
    MetaKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

impl<T> StrictMetaRuleContract for T where
    T: MetaKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

pub trait StrictAnalysisUnitContract:
    AnalysisUnitKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

impl<T> StrictAnalysisUnitContract for T where
    T: AnalysisUnitKind + GeneratedContractMetadata + ContractIsWellFormed
{
}

#[macro_export]
macro_rules! enforce_contract_shape {
    ($type:ty) => {
        const _: () = {
            assert!(
                $crate::validation::contract_shape_validation::validate_contract_instance(&<$type as $crate::contracts::base_contracts::contracts_contract::GeneratedContractMetadata>::INSTANCE),
                "Contract failed structural compile-time shape validation"
            );
        };
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contracts::base_contracts::contracts_contract::{
        Admissibility, Boundary, ContractDetails, ContractInstance, Guarantee, ImplementationRef,
        Prohibition, SubjectKind, Totality, TypeRef,
    };

    const DUMMY_IMPL: ImplementationRef = ImplementationRef {
        module: "dummy",
        type_name: "Dummy",
    };

    const DUMMY_ADMISS: Admissibility = Admissibility {
        explicit: true,
        hidden_state_forbidden: true,
        mixed_roles_forbidden: true,
        domain_restricted: false,
        parameter_restricted: false,
    };

    fn make_base() -> ContractInstance {
        ContractInstance {
            id: "T001",
            name: "Test",
            subject_kind: SubjectKind::BaseType,
            version: "1.0",
            boundary: Boundary::UbiquitousSheaf,
            totality: Totality::Partial,
            schema_ref: None,
            implementation: DUMMY_IMPL,
            guarantees: &[],
            prohibitions: &[],
            witnesses: &[],
            admissibility: DUMMY_ADMISS,
            details: ContractDetails::None,
        }
    }

    #[test]
    fn test_valid_engine() {
        let mut c = make_base();
        c.subject_kind = SubjectKind::Engine;
        c.boundary = Boundary::Domain {
            domain: TypeRef("StateVector"),
        };
        c.guarantees = &[Guarantee::PhiNonIncreasing];
        c.prohibitions = &[Prohibition::NoExternalEffects];
        assert!(validate_engine_contract(&c));
    }

    #[test]
    fn test_invalid_engine_no_phi() {
        let mut c = make_base();
        c.subject_kind = SubjectKind::Engine;
        c.boundary = Boundary::Domain {
            domain: TypeRef("StateVector"),
        };
        c.guarantees = &[]; // missing PhiNonIncreasing
        c.prohibitions = &[Prohibition::NoExternalEffects];
        assert!(!validate_engine_contract(&c));
    }

    #[test]
    fn test_valid_meta_rule() {
        let mut c = make_base();
        c.subject_kind = SubjectKind::MetaRule;
        c.boundary = Boundary::UbiquitousSheaf;
        c.witnesses = &[
            crate::contracts::base_contracts::contracts_contract::WitnessRef {
                test: "test_lift",
                enforced: true,
            },
        ];
        assert!(validate_meta_rule_contract(&c));
    }

    #[test]
    fn test_invalid_meta_rule_has_boundary() {
        let mut c = make_base();
        c.subject_kind = SubjectKind::MetaRule;
        c.boundary = Boundary::Domain {
            domain: TypeRef("String"),
        }; // invalid
        c.witnesses = &[
            crate::contracts::base_contracts::contracts_contract::WitnessRef {
                test: "test_lift",
                enforced: true,
            },
        ];
        assert!(!validate_meta_rule_contract(&c));
    }

    #[test]
    fn test_valid_analysis_unit() {
        let mut c = make_base();
        c.subject_kind = SubjectKind::AnalysisUnit;
        c.guarantees = &[Guarantee::ReadOnly];
        c.prohibitions = &[Prohibition::NoMutation];
        assert!(validate_analysis_unit_contract(&c));
    }

    #[test]
    fn test_invalid_analysis_unit_no_readonly() {
        let mut c = make_base();
        c.subject_kind = SubjectKind::AnalysisUnit;
        c.guarantees = &[]; // missing ReadOnly
        c.prohibitions = &[Prohibition::NoMutation];
        assert!(!validate_analysis_unit_contract(&c));
    }
}
// --- end source: omega_engine_v0.0.1__validation__contract_shape_validation.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__contract_shape_validation.rs bytes=11218 sha256=d0dcb68227c11dfc54899931296943c7bf01eeea9a7c31920e1ab8b6b5f8d97a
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__contract_shape_validation.rs
