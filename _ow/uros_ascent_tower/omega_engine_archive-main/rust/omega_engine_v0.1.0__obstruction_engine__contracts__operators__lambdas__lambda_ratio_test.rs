use crate::obstruction_engine::contracts::contracts_contract::{
    Admissibility, Boundary, ContractDetails, ContractInstance, Guarantee, LambdaDetails,
    LambdaParameterConstraint, Prohibition, SubjectKind,
};

pub const RATIO_TEST_LAMBDA_CONTRACT: ContractInstance = ContractInstance {
    id: "C_LAMBDA_RATIO_TEST_001",
    name: "RatioTestLambda",
    subject_kind: SubjectKind::Lambda,

    boundary: Boundary::DomainCodomain {
        domain: "PowerSeriesInput (coefficient sequence)",
        codomain: "ConvergenceResult (radius, converges, ratio_limit)",
    },

    schema_ref: None,
    implementation_ref:
        "crate::obstruction_engine::operators::lambdas::lambda_ratio_test::RatioTestLambda",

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

    admissibility: Admissibility {
        explicit: true,
        hidden_state_forbidden: true,
        mixed_roles_forbidden: true,
        domain_restricted: true,
        parameter_restricted: false,
    },
    details: ContractDetails::Lambda(LambdaDetails {
        parameter_constraints: &[LambdaParameterConstraint::PreservesFiberDimension],
    }),
};
