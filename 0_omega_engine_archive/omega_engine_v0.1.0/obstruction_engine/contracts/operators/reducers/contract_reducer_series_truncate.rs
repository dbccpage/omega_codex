use crate::obstruction_engine::contracts::contracts_contract::{
    Admissibility, Boundary, Totality, ImplementationRef, WitnessRef, TypeRef, ContractDetails, ContractInstance, Guarantee, Prohibition,
    ReducerDetails, ReducerParameterConstraint, SubjectKind,
};

pub const SERIES_TRUNCATE_REDUCER_CONTRACT: ContractInstance = ContractInstance {
    id: "C_REDUCER_SERIES_TRUNCATE_001",
    name: "SeriesTruncateReducer",
    subject_kind: SubjectKind::Reducer,
    version: "1.0.0",
    totality: Totality::Total,

    boundary: Boundary::DomainCodomain {
        domain: TypeRef("PowerSeriesInput (coefficient sequence)"),
        codomain: TypeRef("PowerSeriesInput (truncated coefficient sequence)"),
    },

    schema_ref: None,
    implementation: ImplementationRef {
        module: "crate::obstruction_engine::operators",
        type_name: "reducers::reducer_series_truncate::SeriesTruncateReducer",
    },

    guarantees: &[
        Guarantee::Deterministic,
        Guarantee::Pure,
        Guarantee::Idempotent,
        Guarantee::SameDomain,
    ],

    prohibitions: &[
        Prohibition::NoSearch,
        Prohibition::NoMutation,
        Prohibition::NoHiddenState,
        Prohibition::NoRuntimeExecution,
        Prohibition::NoExternalEffects,
        Prohibition::NoHeuristics,
        Prohibition::NoTraversal,
        Prohibition::NoOptimization,
    ],

    witnesses: &[],
    admissibility: Admissibility {
        explicit: true,
        hidden_state_forbidden: true,
        mixed_roles_forbidden: true,
        domain_restricted: true,
        parameter_restricted: true,
    },
    details: ContractDetails::Reducer(ReducerDetails {
        parameter_constraints: &[ReducerParameterConstraint::ExcludesTerminalCollapse],
    }),
};
