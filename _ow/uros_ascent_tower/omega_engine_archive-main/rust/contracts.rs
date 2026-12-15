use crate::obstruction_engine::contracts::base_contracts::schema::*;
use std::sync::OnceLock;

pub fn all_contracts() -> &'static [ContractDescriptor] {
    static CONTRACTS: OnceLock<Vec<ContractDescriptor>> = OnceLock::new();
    CONTRACTS.get_or_init(|| {
        vec![ContractDescriptor {
            id: "L001".to_string(),
            name: "IdentityLambda".to_string(),
            kind: Kind::Lambda,
            domain_type: Some("Obstruction".to_string()),
            codomain_type: Some("Obstruction".to_string()),
            subject_type: None,
            runtime_state_type: None,
            governed_layer: None,
            decision_scope: None,
            laws: Some(LawBlock {
                phi: Some(PhiLawDecl::NonIncreasing),
                structure: Some(StructureLawDecl::Preserving),
                effect: Some(EffectLawDecl::Pure),
            }),
            algebra_laws: None,
            governed_algebra_layer: None,
            constraints: ConstraintBlock {
                total_over_domain: Some(true),
                deterministic: Some(true),
                search_forbidden: Some(true),
                hidden_state_forbidden: Some(true),
                iteration_forbidden: Some(true),
                ..Default::default()
            },
        }]
    })
}

pub fn get_contract_by_id(id: &str) -> Option<&'static ContractDescriptor> {
    all_contracts().iter().find(|c| c.id == id)
}
