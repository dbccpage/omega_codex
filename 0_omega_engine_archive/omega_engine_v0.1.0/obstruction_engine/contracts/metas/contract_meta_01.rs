//! # Meta-01 Contract: Cycle Lift
//!
//! Defines the structural contract for Meta-01, the cycle lift operator.
//!
//! ## Classification
//! - **Kind:** MetaRule (operates on graph structure to resolve obstructions)
//! - **Domain:** OperatorLevel — transforms obstruction topology via cycle lifting
//! - **Codomain:** Composability — outputs a modified graph with lifted cycles
//!
//! ## Validated invariants
//! - **Cycle well-formedness:** cycle must have ≥ 3 nodes, no duplicates
//! - **Lift scale finiteness:** lift_scale must be finite
//! - **Node existence:** all cycle indices must exist in the graph
//! - **Name uniqueness:** lifted node names must not collide
//!
//! ## Matching validation file
//! `validation/metas/validation_meta_01.rs`

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::kinds::MetaKind;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::metas::contract_meta::{
    ComplexityLaw, MetaCodomainCategory, MetaContract, MetaDomainCategory, MetaLawDescriptor,
};
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

/// Meta-01 contract marker type.
pub struct Meta01Contract;

impl Sealed for Meta01Contract {}
impl MetaKind for Meta01Contract {}

impl MetaContract for Meta01Contract {
    fn descriptor(&self) -> MetaLawDescriptor {
        MetaLawDescriptor {
            id: "META_01",
            name: "Cycle Lift",
            domain_category: MetaDomainCategory::OperatorLevel,
            subject_types: &["FinitePosetGraph", "Section", "CycleLiftSpec"],
            codomain_category: MetaCodomainCategory::Composability,
            complexity_law: ComplexityLaw {
                bounded_evaluation: true,
                combinatorial_expansion_forbidden: true,
            },
            non_iterative_function: false,
            operator_execution_forbidden: true,
            operator_simulation_forbidden: true,
            directive_judgment_forbidden: true,
        }
    }

    fn failure_modes(&self) -> &'static [&'static str] {
        &[
            "EMPTY_CYCLE",
            "CYCLE_TOO_SHORT",
            "NON_FINITE_LIFT_SCALE",
            "UNKNOWN_NODE_INDEX",
            "DUPLICATE_CYCLE_INDEX",
            "DUPLICATE_NODE_NAME",
            "MISSING_SECTION_VALUE",
        ]
    }
}

/// Witness proving a Meta-01 cycle lift satisfied the contract.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta01ContractWitness;

impl ValidationWitness for Meta01ContractWitness {
    fn property(&self) -> &'static str {
        "meta_01_contract"
    }
}

/// Violations the Meta-01 contract can produce.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Meta01ContractViolation {
    EmptyCycle,
    CycleTooShort,
    NonFiniteLiftScale,
    UnknownNodeIndex,
    DuplicateCycleIndex,
    DuplicateNodeName,
    MissingSectionValue,
}

impl ValidationViolation for Meta01ContractViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::EmptyCycle => "EMPTY_CYCLE",
            Self::CycleTooShort => "CYCLE_TOO_SHORT",
            Self::NonFiniteLiftScale => "NON_FINITE_LIFT_SCALE",
            Self::UnknownNodeIndex => "UNKNOWN_NODE_INDEX",
            Self::DuplicateCycleIndex => "DUPLICATE_CYCLE_INDEX",
            Self::DuplicateNodeName => "DUPLICATE_NODE_NAME",
            Self::MissingSectionValue => "MISSING_SECTION_VALUE",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::contracts::metas::meta_contract::require_meta_contract_shape;

    #[test]
    fn meta_01_passes_shape_gate() {
        require_meta_contract_shape::<Meta01Contract>();
    }
}
