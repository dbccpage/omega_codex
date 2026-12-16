use crate::obstruction_engine::contracts::contracts_contract::{
    Admissibility, Boundary, Totality, ImplementationRef, WitnessRef, TypeRef, ContractDetails, ContractInstance, Guarantee, Prohibition,
    SubjectKind, TransformDetails, TransformParameterConstraint,
};

pub const SERIES_SHIFT_TRANSFORM_CONTRACT: ContractInstance = ContractInstance {
    id: "C_TRANSFORM_SERIES_SHIFT_001",
    name: "SeriesShiftTransform",
    subject_kind: SubjectKind::Transform,
    version: "1.0.0",
    totality: Totality::Total,

    boundary: Boundary::DomainCodomain {
        domain: TypeRef("PowerSeriesInput (coefficient sequence)"),
        codomain: TypeRef("PowerSeriesInput (shifted coefficient sequence)"),
    },

    schema_ref: None,
    implementation: ImplementationRef {
        module: "crate::obstruction_engine::operators",
        type_name: "transforms::transform_series_shift::SeriesShiftTransform",
    },

    guarantees: &[
        Guarantee::Deterministic,
        Guarantee::Pure,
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
    details: ContractDetails::Transform(TransformDetails {
        parameter_constraints: &[TransformParameterConstraint::CanonicalIdentityExclusion],
    }),
};
