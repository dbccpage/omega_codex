// Contract descriptors for primitive scalar BaseTypes.

use crate::obstruction_engine::contracts::base_contracts::schema::{
    ConstraintBlock, ContractDescriptor, Kind,
};

fn primitive_contract(id: &str, name: &str) -> ContractDescriptor {
    ContractDescriptor {
        id: id.into(),
        name: name.into(),
        kind: Kind::BaseType,
        domain_type: None,
        codomain_type: None,
        subject_type: None,
        runtime_state_type: None,
        governed_layer: None,
        decision_scope: None,
        laws: None,
        algebra_laws: None,
        governed_algebra_layer: None,
        constraints: ConstraintBlock::default(),
    }
}

pub fn primitive_bool_contract() -> ContractDescriptor {
    primitive_contract("TYPE_PRIMITIVE_BOOL_001", "PrimitiveBool")
}

pub fn primitive_f64_contract() -> ContractDescriptor {
    primitive_contract("TYPE_PRIMITIVE_F64_001", "PrimitiveF64")
}

pub fn primitive_i64_contract() -> ContractDescriptor {
    primitive_contract("TYPE_PRIMITIVE_I64_001", "PrimitiveI64")
}

pub fn primitive_zn_contract() -> ContractDescriptor {
    primitive_contract("TYPE_PRIMITIVE_ZN_001", "PrimitiveZn")
}

pub fn primitive_scalar_contracts() -> Vec<ContractDescriptor> {
    vec![
        primitive_bool_contract(),
        primitive_f64_contract(),
        primitive_i64_contract(),
        primitive_zn_contract(),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_contracts_are_basetype_descriptors_without_laws() {
        for contract in primitive_scalar_contracts() {
            contract
                .validate()
                .expect("primitive BaseType contract must validate");
            assert_eq!(contract.kind, Kind::BaseType);
            assert!(contract.domain_type.is_none());
            assert!(contract.codomain_type.is_none());
            assert!(contract.laws.is_none());
            assert!(contract.algebra_laws.is_none());
        }
    }
}
