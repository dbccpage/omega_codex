//! # Meta-00 Contract: Φ-Greedy Operator Selection
//!
//! Defines the structural contract for Meta-00, the Φ-greedy operator selector.
//!
//! ## Classification
//! - **Kind:** MetaRule
//! - **Domain:** OperatorLevel — inspects operators and their phi-effects
//! - **Codomain:** Admissibility — outputs which operator to select (or none)
//!
//! ## Validated invariants
//! - **Φ finiteness:** all phi values must be finite before and after application
//! - **Φ descent:** selected operator must strictly decrease Φ
//! - **Dimension preservation:** lambdas must preserve dimension
//! - **Support reduction:** reducers must not increase support
//! - **Threshold gate:** selector respects convergence threshold
//!
//! ## Matching validation file
//! `validation/metas/validation_meta_00.rs`

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::kinds::MetaKind;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::metas::contract_meta::{
    ComplexityLaw, MetaCodomainCategory, MetaContract, MetaDomainCategory, MetaLawDescriptor,
};
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

/// Meta-00 contract marker type.
pub struct Meta00Contract;

impl Sealed for Meta00Contract {}
impl MetaKind for Meta00Contract {}

impl MetaContract for Meta00Contract {
    fn descriptor(&self) -> MetaLawDescriptor {
        MetaLawDescriptor {
            id: "META_00",
            name: "Φ-Greedy Operator Selection",
            domain_category: MetaDomainCategory::OperatorLevel,
            subject_types: &["Operator", "Obstruction"],
            codomain_category: MetaCodomainCategory::Admissibility,
            complexity_law: ComplexityLaw {
                bounded_evaluation: true,
                combinatorial_expansion_forbidden: true,
            },
            non_iterative_function: false, // select() iterates over candidates
            operator_execution_forbidden: false, // must apply ops to measure phi
            operator_simulation_forbidden: false,
            directive_judgment_forbidden: true,
        }
    }

    fn failure_modes(&self) -> &'static [&'static str] {
        &[
            "NON_FINITE_THRESHOLD",
            "NO_PHI_DESCENT",
            "LAMBDA_DIMENSION_VIOLATION",
            "REDUCER_SUPPORT_VIOLATION",
            "NON_FINITE_PHI_BEFORE",
            "NON_FINITE_PHI_AFTER",
            "SELECTION_CONSTRUCTOR_FAILED",
        ]
    }
}

/// Witness proving Meta-00 selection satisfies the contract.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta00ContractWitness {
    pub selected_index: usize,
    pub kind: String,
    pub phi_before: f64,
    pub phi_after: f64,
    pub dim_before: usize,
    pub dim_after: usize,
    pub support_before: usize,
    pub support_after: usize,
}

impl ValidationWitness for Meta00ContractWitness {
    fn property(&self) -> &'static str {
        "meta_00_contract"
    }
}

/// Violations the Meta-00 contract can produce.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Meta00ContractViolation {
    NonFiniteThreshold,
    NoPhiDescent,
    LambdaDimensionViolation,
    ReducerSupportViolation,
    NonFinitePhiBefore,
    NonFinitePhiAfter,
    SelectionConstructorFailed,
}

impl ValidationViolation for Meta00ContractViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteThreshold => "NON_FINITE_THRESHOLD",
            Self::NoPhiDescent => "NO_PHI_DESCENT",
            Self::LambdaDimensionViolation => "LAMBDA_DIMENSION_VIOLATION",
            Self::ReducerSupportViolation => "REDUCER_SUPPORT_VIOLATION",
            Self::NonFinitePhiBefore => "NON_FINITE_PHI_BEFORE",
            Self::NonFinitePhiAfter => "NON_FINITE_PHI_AFTER",
            Self::SelectionConstructorFailed => "SELECTION_CONSTRUCTOR_FAILED",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::contracts::metas::meta_contract::require_meta_contract_shape;

    #[test]
    fn meta_00_passes_shape_gate() {
        require_meta_contract_shape::<Meta00Contract>();
    }

    #[test]
    fn descriptor_is_operator_level() {
        let c = Meta00Contract;
        let d = c.descriptor();
        assert_eq!(d.domain_category, MetaDomainCategory::OperatorLevel);
        assert_eq!(d.codomain_category, MetaCodomainCategory::Admissibility);
    }

    #[test]
    fn failure_codes_match() {
        // Semantic check: verify all declared codes are represented
        let c = Meta00Contract;
        let modes = c.failure_modes();

        let all_violations = vec![
            Meta00ContractViolation::NonFiniteThreshold,
            Meta00ContractViolation::NoPhiDescent,
            Meta00ContractViolation::LambdaDimensionViolation,
            Meta00ContractViolation::ReducerSupportViolation,
            Meta00ContractViolation::NonFinitePhiBefore,
            Meta00ContractViolation::NonFinitePhiAfter,
            Meta00ContractViolation::SelectionConstructorFailed,
        ];

        for v in all_violations {
            assert!(
                modes.contains(&v.code()),
                "Code {} missing from failure_modes",
                v.code()
            );
        }
    }

    #[test]
    fn witness_satisfies_descent() {
        let witness = Meta00ContractWitness {
            selected_index: 0,
            kind: "Lambda".to_string(),
            phi_before: 5.0,
            phi_after: 3.0,
            dim_before: 10,
            dim_after: 10,
            support_before: 4,
            support_after: 4,
        };
        // Semantic property check: phi_after should be strictly less
        assert!(witness.phi_after < witness.phi_before);
    }
}
