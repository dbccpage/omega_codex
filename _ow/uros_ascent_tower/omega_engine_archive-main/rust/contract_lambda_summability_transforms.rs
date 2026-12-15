use crate::obstruction_engine::contracts::contracts_contract::{
    Admissibility, Boundary, Totality, ImplementationRef, WitnessRef, TypeRef, ContractDetails, ContractInstance, Guarantee, LambdaDetails,
    LambdaParameterConstraint, Prohibition, SubjectKind,
};

pub const SUMMABILITYTRANSFORMSLAMBDA_CONTRACT: ContractInstance = ContractInstance {
    id: "C_LAMBDA_SUMMABILITY_TRANSFORMS_001",
    name: "SummabilityTransformsLambda",
    subject_kind: SubjectKind::Lambda,
    version: "1.0.0",
    totality: Totality::Total,

    boundary: Boundary::DomainCodomain {
        domain: TypeRef("NemotronValue"),
        codomain: TypeRef("NemotronValue"),
    },

    schema_ref: None,
    implementation: ImplementationRef {
        module: "crate::obstruction_engine::operators::lambdas::lambda_summability_transforms",
        type_name: "SummabilityTransformsLambda",
    },

    guarantees: &[
        Guarantee::Deterministic,
        Guarantee::Pure,
        Guarantee::PhiNonIncreasing,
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
        parameter_restricted: false,
    },
    details: ContractDetails::Lambda(LambdaDetails {
        parameter_constraints: &[],
    }),
};
