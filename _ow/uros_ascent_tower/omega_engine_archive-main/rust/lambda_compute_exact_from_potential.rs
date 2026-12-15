use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::operators::lambdas::lambda_discrete_gradient::DiscreteGradientLambda;
use crate::obstruction_engine::types::discrete_fields::{DiscreteEdgeField, DiscreteVertexField};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;

pub struct ComputeExactFromPotentialLambda;

impl OperatorIdentity for ComputeExactFromPotentialLambda {
    fn name(&self) -> &'static str {
        "lambda_compute_exact_from_potential"
    }
}

impl LambdaOp<DiscreteVertexField, DiscreteEdgeField> for ComputeExactFromPotentialLambda {
    fn apply(&self, input: &DiscreteVertexField) -> Result<DiscreteEdgeField, LambdaFailure> {
        let op = DiscreteGradientLambda;
        op.apply(input)
    }
}

// Deprecated functional bridge for older solver core strata.
pub fn compute_exact_from_potential(
    graph: &crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph,
    potential: &[f64],
) -> Result<Vec<f64>, String> {
    let vf = DiscreteVertexField {
        graph: graph.clone(),
        values: potential.to_vec(),
    };
    let op = ComputeExactFromPotentialLambda;
    op.apply(&vf)
        .map(|ef| ef.values)
        .map_err(|_| "Gradient calculation failed".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;

    #[test]
    fn test_lambda_dimension_shift() {
        let graph = FinitePosetGraphBuilder::from_named(
            vec!["A".to_string(), "B".to_string()],
            &[("A".to_string(), "B".to_string())],
        )
        .unwrap();

        let vf = DiscreteVertexField {
            graph: graph.clone(),
            values: vec![1.0, 0.0],
        };

        let op = ComputeExactFromPotentialLambda;
        let r1 = op.apply(&vf).unwrap();
        let r2 = op.apply(&vf).unwrap();

        assert_eq!(r1.values, r2.values, "Transform must be deterministic");
        assert_eq!(r1.values.len(), 1, "Output shape must equal edge count");
    }
}

impl LambdaKind for ComputeExactFromPotentialLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for ComputeExactFromPotentialLambda {}
