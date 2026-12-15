use crate::obstruction_engine::contracts::contracts_contract::{
    Admissibility, Boundary, Totality, ImplementationRef, WitnessRef, TypeRef, ContractInstance, Guarantee, Prohibition, SubjectKind,
};

pub const XOR_MASK_TRANSFORM_CONTRACT: ContractInstance = ContractInstance {
    id: "C_TRANSFORM_XOR_MASK_001",
    name: "XorMaskTransform",
    subject_kind: SubjectKind::Transform,
    version: "1.0.0",
    totality: Totality::Total,

    boundary: Boundary::DomainCodomain {
        domain: TypeRef("NemotronValue (8-bit textual binary subspace)"),
        codomain: TypeRef("NemotronValue (8-bit textual binary subspace)"),
    },

    schema_ref: None,
    implementation: ImplementationRef {
        module: "crate::obstruction_engine::operators",
        type_name: "transforms::transform_xor_mask::XorMaskTransform",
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
    details: crate::obstruction_engine::contracts::contracts_contract::ContractDetails::Transform(
        crate::obstruction_engine::contracts::contracts_contract::TransformDetails {
            parameter_constraints: &[crate::obstruction_engine::contracts::contracts_contract::TransformParameterConstraint::CanonicalIdentityExclusion],
        }
    ),
};
