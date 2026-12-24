use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::discrete_fields::{DiscreteEdgeField, DiscreteVertexField};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix;
use nalgebra::DVector;

/// Discrete Divergence Lambda
/// Strictly maps $C^1 \to C^0$ using the adjoint boundary operator $\delta_0^*$.
pub struct DiscreteDivergenceLambda;

impl OperatorIdentity for DiscreteDivergenceLambda {
    fn name(&self) -> &'static str {
        "lambda_discrete_divergence"
    }
}

impl LambdaOp<DiscreteEdgeField, DiscreteVertexField> for DiscreteDivergenceLambda {
    fn apply(&self, input: &DiscreteEdgeField) -> Result<DiscreteVertexField, LambdaFailure> {
        let b = incidence_matrix(input.graph.num_nodes(), input.graph.edges())
            .map_err(|_| LambdaFailure::UndefinedTransformation)?;
        let bt = b.transpose();
        let p_col = DVector::from_column_slice(&input.values);
        let bt_p = &bt * p_col;
        Ok(DiscreteVertexField {
            graph: input.graph.clone(),
            values: bt_p.iter().copied().collect(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;

    #[test]
    fn test_lambda_divergence_adjoint_shift() {
        let graph = FinitePosetGraphBuilder::from_named(
            vec!["A".to_string(), "B".to_string()],
            &[("A".to_string(), "B".to_string())],
        )
        .unwrap();

        let ef = DiscreteEdgeField {
            graph: graph.clone(),
            values: vec![1.0],
        };

        let op = DiscreteDivergenceLambda;
        let r1 = op.apply(&ef).expect("Lambda application must succeed");
        let r2 = op
            .apply(&ef)
            .expect("Lambda application must be deterministic");

        assert_eq!(
            r1.values, r2.values,
            "Operator mathematically non-deterministic"
        );
        assert_eq!(
            r1.values.len(),
            2,
            "Output vertex field shape mismatch for C0 dimension"
        );
    }
}

impl LambdaKind for DiscreteDivergenceLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for DiscreteDivergenceLambda {}
