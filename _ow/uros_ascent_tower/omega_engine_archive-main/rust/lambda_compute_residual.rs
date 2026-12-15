use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
// To fix the residual imports that I deleted.
// Add a deprecated functional bridge for the residual to lambda_compute_residual.rs

use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::discrete_fields::DiscreteEdgeField;

#[derive(Debug, Clone, PartialEq)]
pub struct ResidualInputs {
    pub total: DiscreteEdgeField,
    pub exact: DiscreteEdgeField,
}
impl Sealed for ResidualInputs {}
impl BaseType for ResidualInputs {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

pub struct ComputeResidualLambda;

impl OperatorIdentity for ComputeResidualLambda {
    fn name(&self) -> &'static str {
        "lambda_compute_residual"
    }
}

impl LambdaOp<ResidualInputs, DiscreteEdgeField> for ComputeResidualLambda {
    fn apply(&self, input: &ResidualInputs) -> Result<DiscreteEdgeField, LambdaFailure> {
        let values = input
            .total
            .values
            .iter()
            .zip(input.exact.values.iter())
            .map(|(t, e)| t - e)
            .collect();

        Ok(DiscreteEdgeField {
            graph: input.total.graph.clone(),
            values,
        })
    }
}

// Functional binding for older solver modules
pub fn compute_residual(total: &[f64], exact: &[f64]) -> Vec<f64> {
    total.iter().zip(exact.iter()).map(|(t, e)| t - e).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;

    #[test]
    fn test_lambda_compute_residual_subtraction() {
        let graph = FinitePosetGraphBuilder::from_named(
            vec!["A".to_string(), "B".to_string()],
            &[("A".to_string(), "B".to_string())],
        )
        .unwrap();

        let total = DiscreteEdgeField {
            graph: graph.clone(),
            values: vec![5.0, 3.0],
        };
        let exact = DiscreteEdgeField {
            graph: graph.clone(),
            values: vec![2.0, 1.0],
        };
        let payload = ResidualInputs { total, exact };

        let op = ComputeResidualLambda;
        let r1 = op.apply(&payload).expect("Lambda application must succeed");
        let r2 = op
            .apply(&payload)
            .expect("Lambda application must be deterministic");

        assert_eq!(
            r1.values, r2.values,
            "Operator mathematically non-deterministic"
        );
        assert_eq!(
            r1.values,
            vec![3.0, 2.0],
            "Output geometry subtraction failed"
        );
    }
}

impl LambdaKind for ComputeResidualLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for ComputeResidualLambda {}
