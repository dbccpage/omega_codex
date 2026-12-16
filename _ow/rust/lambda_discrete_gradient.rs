use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::discrete_fields::{DiscreteEdgeField, DiscreteVertexField};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;
use nalgebra::DVector;

/// Discrete Gradient Lambda
/// Strictly maps $C^0 \to C^1$ across a poseted graph using the coboundary operator $\delta_0$.
pub struct DiscreteGradientLambda;

impl OperatorIdentity for DiscreteGradientLambda {
    fn name(&self) -> &'static str {
        "lambda_discrete_gradient"
    }
}

impl LambdaOp<DiscreteVertexField, DiscreteEdgeField> for DiscreteGradientLambda {
    fn apply(&self, input: &DiscreteVertexField) -> Result<DiscreteEdgeField, LambdaFailure> {
        let b = incidence_matrix(input.graph.num_nodes(), input.graph.edges())
            .map_err(|_| LambdaFailure::UndefinedTransformation)?;
        let f_col = DVector::from_column_slice(&input.values);
        let bf = &b * f_col;
        Ok(DiscreteEdgeField {
            graph: input.graph.clone(),
            values: bf.iter().copied().collect(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;

    #[test]
    fn test_lambda_gradient_dimension_shift() {
        let graph = FinitePosetGraphBuilder::from_named(
            vec!["A".to_string(), "B".to_string()],
            &[("A".to_string(), "B".to_string())],
        )
        .unwrap();

        let vf = DiscreteVertexField {
            graph: graph.clone(),
            values: vec![1.0, -1.0],
        };

        let op = DiscreteGradientLambda;
        let r1 = op.apply(&vf).expect("Lambda application must succeed");
        let r2 = op
            .apply(&vf)
            .expect("Lambda application must be deterministic");

        assert_eq!(
            r1.values, r2.values,
            "Operator mathematically non-deterministic"
        );
        assert_eq!(
            r1.values.len(),
            1,
            "Output edge field shape mismatch for C1 dimension"
        );
    }
}

impl LambdaKind for DiscreteGradientLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for DiscreteGradientLambda {}
