use crate::obstruction_engine::contracts::traits::operator::{LambdaOp, ReducerOp};
use crate::obstruction_engine::contracts::traits::operator_identity::{
    LambdaKind, OperatorIdentity, ReducerKind, ReducerLaw, InvariantId, ReductionMeasureId,
};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::{
    BoundaryFace, CoherenceWord, FiniteCategorySpec, IndexedFamilySpec, KanExtensionInput,
    KanExtensionResult, LawvereTerm, LawvereValue, SimplexSpec, SimplicialBoundary,
    SimplicialMapInput, SimplicialMapResult, TotalCategorySpec, YonedaProfile,
};
use std::collections::{BTreeMap, BTreeSet};

pub struct YonedaEmbeddingLambda;
pub struct GrothendieckTotalizationLambda;
pub struct LawvereEvaluationLambda;
pub struct MacLaneCoherenceReducer;
pub struct KanExtensionLambda;
pub struct SimplicialBoundaryLambda;
pub struct SimplicialMapLambda;

impl OperatorIdentity for YonedaEmbeddingLambda {
    fn name(&self) -> &'static str {
        "lambda_171_yoneda_embedding"
    }
}

impl LambdaKind for YonedaEmbeddingLambda {}

impl LambdaOp<FiniteCategorySpec, YonedaProfile> for YonedaEmbeddingLambda {
    fn apply(&self, input: &FiniteCategorySpec) -> Result<YonedaProfile, LambdaFailure> {
        let object = input
            .objects
            .first()
            .cloned()
            .ok_or(LambdaFailure::OutsideAdmissibleDomain)?;

        let incoming = input
            .morphisms
            .iter()
            .filter(|m| m.target == object)
            .count();
        let outgoing = input
            .morphisms
            .iter()
            .filter(|m| m.source == object)
            .count();
        let object_count = input.objects.iter().collect::<BTreeSet<_>>().len();

        Ok(YonedaProfile {
            object,
            incoming,
            outgoing,
            separates_objects: object_count == input.objects.len(),
        })
    }
}

impl OperatorIdentity for GrothendieckTotalizationLambda {
    fn name(&self) -> &'static str {
        "lambda_172_grothendieck_totalization"
    }
}

impl LambdaKind for GrothendieckTotalizationLambda {}

impl LambdaOp<IndexedFamilySpec, TotalCategorySpec> for GrothendieckTotalizationLambda {
    fn apply(&self, input: &IndexedFamilySpec) -> Result<TotalCategorySpec, LambdaFailure> {
        let mut objects = Vec::new();
        let mut projection = Vec::new();

        for (base, fiber) in &input.fibers {
            for object in fiber {
                let total = format!("{base}:{object}");
                objects.push(total.clone());
                projection.push((total, base.clone()));
            }
        }

        (!objects.is_empty())
            .then_some(TotalCategorySpec {
                objects,
                projection,
            })
            .ok_or(LambdaFailure::OutsideAdmissibleDomain)
    }
}

impl OperatorIdentity for LawvereEvaluationLambda {
    fn name(&self) -> &'static str {
        "lambda_173_lawvere_evaluation"
    }
}

impl LambdaKind for LawvereEvaluationLambda {}

impl LambdaOp<LawvereTerm, LawvereValue> for LawvereEvaluationLambda {
    fn apply(&self, input: &LawvereTerm) -> Result<LawvereValue, LambdaFailure> {
        let value = match input.operation.as_str() {
            "add" => input.args.iter().sum(),
            "mul" => input.args.iter().product(),
            "min" => *input
                .args
                .iter()
                .min()
                .ok_or(LambdaFailure::OutsideAdmissibleDomain)?,
            "max" => *input
                .args
                .iter()
                .max()
                .ok_or(LambdaFailure::OutsideAdmissibleDomain)?,
            "id" => *input
                .args
                .first()
                .ok_or(LambdaFailure::OutsideAdmissibleDomain)?,
            _ => return Err(LambdaFailure::UndefinedTransformation),
        };
        Ok(LawvereValue { value })
    }
}

impl OperatorIdentity for MacLaneCoherenceReducer {
    fn name(&self) -> &'static str {
        "reducer_174_mac_lane_coherence"
    }
}

impl ReducerKind for MacLaneCoherenceReducer {}

impl ReducerOp<CoherenceWord> for MacLaneCoherenceReducer {
    fn apply(&self, input: &CoherenceWord) -> Result<CoherenceWord, ReducerFailure> {
        let mut factors = input
            .factors
            .iter()
            .map(|factor| {
                factor
                    .chars()
                    .filter(|c| *c != '(' && *c != ')' && !c.is_whitespace())
                    .collect::<String>()
            })
            .filter(|factor| !factor.is_empty())
            .collect::<Vec<_>>();

        factors.dedup();
        Ok(CoherenceWord { factors })
    }

    fn law(&self) -> &'static ReducerLaw {
        static LAW: ReducerLaw = ReducerLaw {
            reduction_measure: ReductionMeasureId("Factor_Count"),
            preserved_invariants: &[InvariantId("Category_Equivalence")],
            canonical_form: None,
        };
        &LAW
    }
}

impl OperatorIdentity for KanExtensionLambda {
    fn name(&self) -> &'static str {
        "lambda_175_kan_extension"
    }
}

impl LambdaKind for KanExtensionLambda {}

impl LambdaOp<KanExtensionInput, KanExtensionResult> for KanExtensionLambda {
    fn apply(&self, input: &KanExtensionInput) -> Result<KanExtensionResult, LambdaFailure> {
        let source_values = input
            .source_values
            .iter()
            .cloned()
            .collect::<BTreeMap<_, _>>();
        let mut target_values = BTreeMap::<String, i64>::new();

        for (source, target) in &input.target_map {
            let value = source_values
                .get(source)
                .ok_or(LambdaFailure::OutsideAdmissibleDomain)?;
            *target_values.entry(target.clone()).or_insert(0) += value;
        }

        Ok(KanExtensionResult {
            target_values: target_values.into_iter().collect(),
        })
    }
}

impl OperatorIdentity for SimplicialBoundaryLambda {
    fn name(&self) -> &'static str {
        "lambda_176_simplicial_boundary"
    }
}

impl LambdaKind for SimplicialBoundaryLambda {}

impl LambdaOp<SimplexSpec, SimplicialBoundary> for SimplicialBoundaryLambda {
    fn apply(&self, input: &SimplexSpec) -> Result<SimplicialBoundary, LambdaFailure> {
        (!input.vertices.is_empty())
            .then_some(())
            .ok_or(LambdaFailure::OutsideAdmissibleDomain)?;

        let faces = input
            .vertices
            .iter()
            .enumerate()
            .map(|(i, omitted)| {
                let vertices = input
                    .vertices
                    .iter()
                    .enumerate()
                    .filter_map(|(j, v)| (i != j).then(|| v.clone()))
                    .collect();
                BoundaryFace {
                    omitted_vertex: omitted.clone(),
                    sign: if i % 2 == 0 { 1 } else { -1 },
                    vertices,
                }
            })
            .collect();

        Ok(SimplicialBoundary { faces })
    }
}

impl OperatorIdentity for SimplicialMapLambda {
    fn name(&self) -> &'static str {
        "lambda_177_simplicial_map"
    }
}

impl LambdaKind for SimplicialMapLambda {}

impl LambdaOp<SimplicialMapInput, SimplicialMapResult> for SimplicialMapLambda {
    fn apply(&self, input: &SimplicialMapInput) -> Result<SimplicialMapResult, LambdaFailure> {
        let vertex_map = input.vertex_map.iter().cloned().collect::<BTreeMap<_, _>>();
        let mut image_vertices = Vec::new();

        for vertex in &input.simplex.vertices {
            image_vertices.push(
                vertex_map
                    .get(vertex)
                    .cloned()
                    .ok_or(LambdaFailure::OutsideAdmissibleDomain)?,
            );
        }

        let distinct = image_vertices.iter().collect::<BTreeSet<_>>().len();
        Ok(SimplicialMapResult {
            is_degenerate: distinct < image_vertices.len(),
            image_vertices,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::types::FiniteMorphismSpec;

    #[test]
    fn yoneda_profile_counts_incident_homs() {
        let cat = FiniteCategorySpec {
            objects: vec!["A".to_string(), "B".to_string()],
            morphisms: vec![
                FiniteMorphismSpec {
                    name: "id_A".to_string(),
                    source: "A".to_string(),
                    target: "A".to_string(),
                },
                FiniteMorphismSpec {
                    name: "f".to_string(),
                    source: "A".to_string(),
                    target: "B".to_string(),
                },
            ],
        };

        let profile = YonedaEmbeddingLambda.apply(&cat).unwrap();
        assert_eq!(profile.object, "A");
        assert_eq!(profile.incoming, 1);
        assert_eq!(profile.outgoing, 2);
        assert!(profile.separates_objects);
    }

    #[test]
    fn kan_extension_sums_over_target_fibers() {
        let input = KanExtensionInput {
            source_values: vec![("a".to_string(), 2), ("b".to_string(), 3)],
            target_map: vec![
                ("a".to_string(), "x".to_string()),
                ("b".to_string(), "x".to_string()),
            ],
        };

        let result = KanExtensionLambda.apply(&input).unwrap();
        assert_eq!(result.target_values, vec![("x".to_string(), 5)]);
    }

    #[test]
    fn simplicial_boundary_omits_each_vertex_with_alternating_sign() {
        let simplex = SimplexSpec {
            vertices: vec!["a".to_string(), "b".to_string(), "c".to_string()],
        };

        let boundary = SimplicialBoundaryLambda.apply(&simplex).unwrap();
        assert_eq!(boundary.faces.len(), 3);
        assert_eq!(
            boundary.faces[0].vertices,
            vec!["b".to_string(), "c".to_string()]
        );
        assert_eq!(boundary.faces[1].sign, -1);
    }

    #[test]
    fn simplicial_map_detects_degenerate_image() {
        let input = SimplicialMapInput {
            simplex: SimplexSpec {
                vertices: vec!["a".to_string(), "b".to_string()],
            },
            vertex_map: vec![
                ("a".to_string(), "x".to_string()),
                ("b".to_string(), "x".to_string()),
            ],
        };

        let result = SimplicialMapLambda.apply(&input).unwrap();
        assert!(result.is_degenerate);
        assert_eq!(
            result.image_vertices,
            vec!["x".to_string(), "x".to_string()]
        );
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for YonedaEmbeddingLambda {}
