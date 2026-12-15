use crate::obstruction_engine::contracts::traits::operator::ReducerOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{
    OperatorIdentity, ReducerKind, ReducerLaw, InvariantId, ReductionMeasureId,
};
use crate::obstruction_engine::types::discrete_fields::DiscreteEdgeField;
use crate::obstruction_engine::types::failure_reducer::ReducerFailure;

pub struct ClipDualReducer {
    pub lower: f64,
    pub upper: f64,
}

impl ClipDualReducer {
    pub fn new(lower: f64, upper: f64) -> Result<Self, ReducerFailure> {
        if !lower.is_finite() || !upper.is_finite() || lower > upper {
            return Err(ReducerFailure::ReductionUndefined {
                reason: "Invalid bounds",
            });
        }
        Ok(Self { lower, upper })
    }
}

impl OperatorIdentity for ClipDualReducer {
    fn name(&self) -> &'static str {
        "reducer_clip_dual"
    }
}

impl ReducerOp<DiscreteEdgeField> for ClipDualReducer {
    fn apply(&self, input: &DiscreteEdgeField) -> Result<DiscreteEdgeField, ReducerFailure> {
        let clipped = input
            .values
            .iter()
            .map(|&val| val.clamp(self.lower, self.upper))
            .collect();
        Ok(DiscreteEdgeField {
            graph: input.graph.clone(),
            values: clipped,
        })
    }

    fn law(&self) -> &'static ReducerLaw {
        static LAW: ReducerLaw = ReducerLaw {
            reduction_measure: ReductionMeasureId("Magnitude_Exceeding_Bounds"),
            preserved_invariants: &[InvariantId("Graph_Topology")],
            canonical_form: None,
        };
        &LAW
    }
}

// Deprecated functional binding for solver loops still using the old signature.
pub fn clip_dual(edge_field: &[f64], lower: f64, upper: f64) -> Vec<f64> {
    edge_field
        .iter()
        .map(|&val| val.clamp(lower, upper))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;

    #[test]
    fn test_idempotence() {
        let graph = FinitePosetGraphBuilder::from_named(
            vec!["A".to_string(), "B".to_string()],
            &[("A".to_string(), "B".to_string())],
        )
        .unwrap();

        let input = DiscreteEdgeField {
            graph,
            values: vec![-2.0],
        };

        let op = ClipDualReducer::new(-1.0, 1.0).unwrap();
        let run1 = op.apply(&input).unwrap();
        let run2 = op.apply(&run1).unwrap();
        assert_eq!(run1.values, run2.values, "Reducer must be idempotent");
        assert!(
            run1.values.iter().all(|&v| v >= -1.0 && v <= 1.0),
            "Structure reduction must bound values"
        );
    }
}

impl ReducerKind for ClipDualReducer {}
