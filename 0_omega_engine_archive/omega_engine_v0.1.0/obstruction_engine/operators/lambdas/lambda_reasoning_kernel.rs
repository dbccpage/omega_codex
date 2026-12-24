use crate::obstruction_engine::contracts::traits::operator::{LambdaOp, ReducerOp, TransformOp};
use crate::obstruction_engine::contracts::traits::operator_identity::{
    LambdaKind, OperatorIdentity, ReducerKind, TransformKind, ReducerLaw, InvariantId, ReductionMeasureId,
};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::types::{
    ReasoningAnswer, ReasoningDomain, ReasoningFrame, ReasoningOperatorCall, ReasoningProblem,
};
use std::collections::BTreeSet;

pub struct ReasoningFrameBuilderLambda;
pub struct ReasoningNormalizeTransform;
pub struct ProblemDecompositionLambda;
pub struct LambdaSelectionLambda;
pub struct LambdaOrderingTransform;
pub struct AbstractionReducer;
pub struct CrossDomainFusionLambda;
pub struct LemmaExtractorLambda;
pub struct CaseAnalysisTransform;
pub struct ContradictionFinderReducer;
pub struct AnalogyGeneratorLambda;
pub struct ConjectureRefinerTransform;
pub struct ReasoningVerificationReducer;
pub struct AnswerSynthesisLambda;

impl OperatorIdentity for ReasoningFrameBuilderLambda {
    fn name(&self) -> &'static str {
        "lambda_reasoning_frame_builder"
    }
}

impl LambdaKind for ReasoningFrameBuilderLambda {}

impl LambdaOp<ReasoningProblem, ReasoningFrame> for ReasoningFrameBuilderLambda {
    fn apply(&self, input: &ReasoningProblem) -> Result<ReasoningFrame, LambdaFailure> {
        (!input.goal.trim().is_empty())
            .then_some(())
            .ok_or(LambdaFailure::OutsideAdmissibleDomain)?;
        Ok(ReasoningFrame::from_problem(input))
    }
}

impl OperatorIdentity for ReasoningNormalizeTransform {
    fn name(&self) -> &'static str {
        "transform_reasoning_normalize"
    }
}

impl TransformKind for ReasoningNormalizeTransform {}

impl TransformOp<ReasoningFrame> for ReasoningNormalizeTransform {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, TransformFailure> {
        let mut out = input.clone();
        out.tokens = tokenize_all(&out.givens, &out.goal);
        out.quantities = extract_quantities(&out.tokens);
        out.entities = extract_entities(&out.givens, &out.goal);
        out.domains = classify_domains(&out.tokens);
        push_trace(&mut out, "normalized_tokens_entities_quantities_domains");
        Ok(out)
    }
}

impl OperatorIdentity for ProblemDecompositionLambda {
    fn name(&self) -> &'static str {
        "lambda_101_problem_decomposition"
    }
}

impl LambdaKind for ProblemDecompositionLambda {}

impl LambdaOp<ReasoningFrame, ReasoningFrame> for ProblemDecompositionLambda {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, LambdaFailure> {
        let mut out = input.clone();
        let goal = input.goal.trim();
        if goal.is_empty() {
            return Err(LambdaFailure::OutsideAdmissibleDomain);
        }

        add_unique(&mut out.subgoals, format!("establish_goal: {goal}"));
        if !input.givens.is_empty() {
            add_unique(&mut out.subgoals, "normalize_given_facts".to_string());
            add_unique(&mut out.subgoals, "map_given_facts_to_goal".to_string());
        }
        if contains_any(
            &input.tokens,
            &["prove", "show", "therefore", "implies", "if", "then"],
        ) {
            add_unique(&mut out.subgoals, "construct_proof_chain".to_string());
        }
        if contains_any(
            &input.tokens,
            &["min", "max", "least", "greatest", "optimal"],
        ) {
            add_unique(
                &mut out.subgoals,
                "optimize_objective_under_constraints".to_string(),
            );
        }
        if contains_any(&input.tokens, &["all", "every", "exists", "some", "none"]) {
            add_unique(
                &mut out.subgoals,
                "handle_quantifiers_and_cases".to_string(),
            );
        }
        push_trace(&mut out, "L101_decomposed_goal");
        Ok(out)
    }
}

impl OperatorIdentity for LambdaSelectionLambda {
    fn name(&self) -> &'static str {
        "lambda_102_operator_selection"
    }
}

impl LambdaKind for LambdaSelectionLambda {}

impl LambdaOp<ReasoningFrame, ReasoningFrame> for LambdaSelectionLambda {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, LambdaFailure> {
        let mut out = input.clone();

        add_operator(&mut out, 101, "problem_decomposition", "decompose");
        add_operator(&mut out, 103, "lambda_ordering", "order");
        add_operator(&mut out, 108, "self_consistency_check", "verify");

        for domain in &input.domains {
            match domain {
                ReasoningDomain::Algebra => add_operator(&mut out, 13, "linear_algebra", "compute"),
                ReasoningDomain::Geometry => {
                    add_operator(&mut out, 23, "differential_geometry", "compute")
                }
                ReasoningDomain::Calculus => {
                    add_operator(&mut out, 5, "differentiation", "compute")
                }
                ReasoningDomain::Probability => {
                    add_operator(&mut out, 15, "probability", "compute")
                }
                ReasoningDomain::Logic => add_operator(&mut out, 63, "proof_theory", "prove"),
                ReasoningDomain::Algorithms => {
                    add_operator(&mut out, 37, "graph_algorithm", "search")
                }
                ReasoningDomain::Physics => add_operator(&mut out, 58, "mechanics", "model"),
                ReasoningDomain::Language => {
                    add_operator(&mut out, 34, "semantic_manifold", "parse")
                }
                ReasoningDomain::Planning => add_operator(&mut out, 14, "optimization", "plan"),
                ReasoningDomain::Unknown => {}
            }
        }

        push_trace(&mut out, "L102_selected_operator_cover");
        Ok(out)
    }
}

impl OperatorIdentity for LambdaOrderingTransform {
    fn name(&self) -> &'static str {
        "transform_103_lambda_ordering"
    }
}

impl TransformKind for LambdaOrderingTransform {}

impl TransformOp<ReasoningFrame> for LambdaOrderingTransform {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, TransformFailure> {
        let mut out = input.clone();
        out.operator_plan
            .sort_by_key(|op| operator_phase_rank(op.role));
        out.operator_plan.dedup_by_key(|op| op.lambda_id);
        push_trace(&mut out, "L103_ordered_operator_plan");
        Ok(out)
    }
}

impl OperatorIdentity for AbstractionReducer {
    fn name(&self) -> &'static str {
        "reducer_104_abstraction"
    }
}

impl ReducerKind for AbstractionReducer {}

impl ReducerOp<ReasoningFrame> for AbstractionReducer {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, ReducerFailure> {
        let mut out = input.clone();
        dedupe(&mut out.tokens);
        dedupe(&mut out.entities);
        dedupe(&mut out.subgoals);
        dedupe(&mut out.lemmas);
        out.domains = dedupe_domains(&out.domains);
        out.operator_plan.sort_by_key(|op| op.lambda_id);
        out.operator_plan.dedup_by_key(|op| op.lambda_id);
        push_trace(&mut out, "L104_reduced_to_distinct_structural_atoms");
        Ok(out)
    }

    fn law(&self) -> &'static ReducerLaw {
        static LAW: ReducerLaw = ReducerLaw {
            reduction_measure: ReductionMeasureId("Atom_Count"),
            preserved_invariants: &[InvariantId("Semantic_Equivalence")],
            canonical_form: None,
        };
        &LAW
    }
}

impl OperatorIdentity for CrossDomainFusionLambda {
    fn name(&self) -> &'static str {
        "lambda_105_cross_domain_fusion"
    }
}

impl LambdaKind for CrossDomainFusionLambda {}

impl LambdaOp<ReasoningFrame, ReasoningFrame> for CrossDomainFusionLambda {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, LambdaFailure> {
        let mut out = input.clone();
        if input.domains.len() >= 2 {
            add_operator(&mut out, 105, "cross_domain_fusion", "fuse");
            add_unique(
                &mut out.lemmas,
                "shared_invariant_between_detected_domains".to_string(),
            );
        }
        if has_domain(input, ReasoningDomain::Logic) && has_domain(input, ReasoningDomain::Algebra)
        {
            add_operator(&mut out, 173, "functorial_semantics", "bridge");
        }
        if has_domain(input, ReasoningDomain::Geometry)
            && has_domain(input, ReasoningDomain::Physics)
        {
            add_operator(&mut out, 55, "connection_curvature", "bridge");
        }
        push_trace(&mut out, "L105_fused_cross_domain_structure");
        Ok(out)
    }
}

impl OperatorIdentity for LemmaExtractorLambda {
    fn name(&self) -> &'static str {
        "lambda_115_lemma_extractor"
    }
}

impl LambdaKind for LemmaExtractorLambda {}

impl LambdaOp<ReasoningFrame, ReasoningFrame> for LemmaExtractorLambda {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, LambdaFailure> {
        let mut out = input.clone();
        for given in &input.givens {
            let lower = given.to_ascii_lowercase();
            if lower.contains("if ") && lower.contains(" then ") {
                add_unique(&mut out.lemmas, format!("conditional: {given}"));
            } else if lower.contains('=') {
                add_unique(&mut out.lemmas, format!("equational: {given}"));
            } else if lower.contains("all ") || lower.contains("every ") {
                add_unique(&mut out.lemmas, format!("universal: {given}"));
            }
        }
        if input.quantities.len() >= 2 {
            add_unique(&mut out.lemmas, "numeric_relation_available".to_string());
        }
        push_trace(&mut out, "L115_extracted_reusable_lemmas");
        Ok(out)
    }
}

impl OperatorIdentity for CaseAnalysisTransform {
    fn name(&self) -> &'static str {
        "transform_117_case_analysis"
    }
}

impl TransformKind for CaseAnalysisTransform {}

impl TransformOp<ReasoningFrame> for CaseAnalysisTransform {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, TransformFailure> {
        let mut out = input.clone();
        if contains_any(&input.tokens, &["positive", "negative", "zero"]) {
            add_unique(
                &mut out.cases,
                "sign_cases: negative | zero | positive".to_string(),
            );
        }
        if contains_any(&input.tokens, &["true", "false", "boolean"]) {
            add_unique(&mut out.cases, "boolean_cases: false | true".to_string());
        }
        if contains_any(&input.tokens, &["empty", "nonempty", "none", "some"]) {
            add_unique(
                &mut out.cases,
                "existence_cases: empty | nonempty".to_string(),
            );
        }
        if out.cases.is_empty() && contains_any(&input.tokens, &["all", "every", "exists", "some"])
        {
            add_unique(
                &mut out.cases,
                "quantifier_cases: witness | no_witness".to_string(),
            );
        }
        push_trace(&mut out, "L117_constructed_case_partition");
        Ok(out)
    }
}

impl OperatorIdentity for ContradictionFinderReducer {
    fn name(&self) -> &'static str {
        "reducer_118_contradiction_finder"
    }
}

impl ReducerKind for ContradictionFinderReducer {}

impl ReducerOp<ReasoningFrame> for ContradictionFinderReducer {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, ReducerFailure> {
        let mut out = input.clone();
        for given in &input.givens {
            let lower = given.to_ascii_lowercase();
            if lower.contains("not ") {
                let positive = lower.replace("not ", "");
                if input
                    .givens
                    .iter()
                    .any(|candidate| candidate.to_ascii_lowercase() == positive)
                {
                    add_unique(
                        &mut out.contradictions,
                        format!("statement_and_negation: {given}"),
                    );
                }
            }
            if lower.contains("impossible") && lower.contains("required") {
                add_unique(
                    &mut out.contradictions,
                    format!("required_impossible: {given}"),
                );
            }
        }
        push_trace(&mut out, "L118_reduced_contradictions");
        Ok(out)
    }

    fn law(&self) -> &'static ReducerLaw {
        static LAW: ReducerLaw = ReducerLaw {
            reduction_measure: ReductionMeasureId("Contradiction_Count"),
            preserved_invariants: &[InvariantId("Logical_Validity")],
            canonical_form: None,
        };
        &LAW
    }
}

impl OperatorIdentity for AnalogyGeneratorLambda {
    fn name(&self) -> &'static str {
        "lambda_119_analogy_generator"
    }
}

impl LambdaKind for AnalogyGeneratorLambda {}

impl LambdaOp<ReasoningFrame, ReasoningFrame> for AnalogyGeneratorLambda {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, LambdaFailure> {
        let mut out = input.clone();
        for domain in &input.domains {
            let analogy = match domain {
                ReasoningDomain::Algebra => {
                    "algebraic analogy: objects as variables, relations as equations"
                }
                ReasoningDomain::Geometry => "geometric analogy: constraints as intersections",
                ReasoningDomain::Calculus => "calculus analogy: local rate controls global change",
                ReasoningDomain::Probability => {
                    "probability analogy: belief update by conditioning"
                }
                ReasoningDomain::Logic => "logic analogy: proof search as graph reachability",
                ReasoningDomain::Algorithms => "algorithmic analogy: state space plus invariant",
                ReasoningDomain::Physics => "physics analogy: conservation law as invariant",
                ReasoningDomain::Language => "language analogy: syntax tree with semantic fibers",
                ReasoningDomain::Planning => "planning analogy: objective with constraints",
                ReasoningDomain::Unknown => continue,
            };
            add_unique(&mut out.analogies, analogy.to_string());
        }
        push_trace(&mut out, "L119_generated_structural_analogies");
        Ok(out)
    }
}

impl OperatorIdentity for ConjectureRefinerTransform {
    fn name(&self) -> &'static str {
        "transform_120_conjecture_refiner"
    }
}

impl TransformKind for ConjectureRefinerTransform {}

impl TransformOp<ReasoningFrame> for ConjectureRefinerTransform {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, TransformFailure> {
        let mut out = input.clone();
        if !out.contradictions.is_empty() {
            add_unique(
                &mut out.subgoals,
                "weaken_or_condition_goal_due_to_contradiction".to_string(),
            );
        }
        if contains_any(&out.tokens, &["always", "never"]) && out.cases.is_empty() {
            add_unique(
                &mut out.subgoals,
                "test_absolute_claim_against_boundary_cases".to_string(),
            );
        }
        push_trace(&mut out, "L120_refined_claim_conditions");
        Ok(out)
    }
}

impl OperatorIdentity for ReasoningVerificationReducer {
    fn name(&self) -> &'static str {
        "reducer_159_reasoning_verification"
    }
}

impl ReducerKind for ReasoningVerificationReducer {}

impl ReducerOp<ReasoningFrame> for ReasoningVerificationReducer {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningFrame, ReducerFailure> {
        let mut out = input.clone();
        if out.operator_plan.is_empty() {
            add_unique(
                &mut out.contradictions,
                "no_operator_plan_available_for_goal".to_string(),
            );
        }
        if out.subgoals.is_empty() {
            add_unique(
                &mut out.subgoals,
                "derive_goal_directly_from_givens".to_string(),
            );
        }
        dedupe(&mut out.contradictions);
        push_trace(&mut out, "L159_verified_reasoning_frame");
        Ok(out)
    }

    fn law(&self) -> &'static ReducerLaw {
        static LAW: ReducerLaw = ReducerLaw {
            reduction_measure: ReductionMeasureId("Unverified_Step_Count"),
            preserved_invariants: &[InvariantId("Proof_Traceability")],
            canonical_form: None,
        };
        &LAW
    }
}

impl OperatorIdentity for AnswerSynthesisLambda {
    fn name(&self) -> &'static str {
        "lambda_160_answer_synthesis"
    }
}

impl LambdaKind for AnswerSynthesisLambda {}

impl LambdaOp<ReasoningFrame, ReasoningAnswer> for AnswerSynthesisLambda {
    fn apply(&self, input: &ReasoningFrame) -> Result<ReasoningAnswer, LambdaFailure> {
        let conclusion = if input.contradictions.is_empty() {
            format!(
                "Goal '{}' is reduced to {} subgoal(s) over {} operator(s).",
                input.goal,
                input.subgoals.len().max(1),
                input.operator_plan.len()
            )
        } else {
            format!(
                "Goal '{}' is blocked by {} contradiction(s).",
                input.goal,
                input.contradictions.len()
            )
        };

        let mut support = Vec::new();
        support.extend(input.lemmas.clone());
        support.extend(input.subgoals.clone());
        if support.is_empty() {
            support.extend(input.givens.clone());
        }

        Ok(ReasoningAnswer {
            conclusion,
            support,
            unresolved: input.contradictions.clone(),
            trace: input.trace.clone(),
        })
    }
}

pub fn run_deterministic_reasoning_pipeline(
    problem: &ReasoningProblem,
) -> Result<ReasoningAnswer, LambdaFailure> {
    let frame = ReasoningFrameBuilderLambda.apply(problem)?;
    let frame = ReasoningNormalizeTransform
        .apply(&frame)
        .map_err(|_| LambdaFailure::UndefinedTransformation)?;
    let frame = ProblemDecompositionLambda.apply(&frame)?;
    let frame = LambdaSelectionLambda.apply(&frame)?;
    let frame = LambdaOrderingTransform
        .apply(&frame)
        .map_err(|_| LambdaFailure::UndefinedTransformation)?;
    let frame = CrossDomainFusionLambda.apply(&frame)?;
    let frame = LemmaExtractorLambda.apply(&frame)?;
    let frame = CaseAnalysisTransform
        .apply(&frame)
        .map_err(|_| LambdaFailure::UndefinedTransformation)?;
    let frame = ContradictionFinderReducer
        .apply(&frame)
        .map_err(|_| LambdaFailure::InvariantViolation)?;
    let frame = AnalogyGeneratorLambda.apply(&frame)?;
    let frame = ConjectureRefinerTransform
        .apply(&frame)
        .map_err(|_| LambdaFailure::UndefinedTransformation)?;
    let frame = AbstractionReducer
        .apply(&frame)
        .map_err(|_| LambdaFailure::InvariantViolation)?;
    let frame = ReasoningVerificationReducer
        .apply(&frame)
        .map_err(|_| LambdaFailure::InvariantViolation)?;
    AnswerSynthesisLambda.apply(&frame)
}

fn tokenize_all(givens: &[String], goal: &str) -> Vec<String> {
    givens
        .iter()
        .chain(std::iter::once(&goal.to_string()))
        .flat_map(|s| tokenize(s))
        .collect()
}

fn tokenize(value: &str) -> Vec<String> {
    value
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '-' && c != '=')
        .filter(|part| !part.is_empty())
        .map(|part| part.to_ascii_lowercase())
        .collect()
}

fn extract_quantities(tokens: &[String]) -> Vec<i64> {
    tokens
        .iter()
        .filter_map(|token| token.parse::<i64>().ok())
        .collect()
}

fn extract_entities(givens: &[String], goal: &str) -> Vec<String> {
    let mut entities = BTreeSet::new();
    for word in givens
        .iter()
        .chain(std::iter::once(&goal.to_string()))
        .flat_map(|s| s.split_whitespace())
    {
        let cleaned = word.trim_matches(|c: char| !c.is_ascii_alphanumeric());
        if cleaned
            .chars()
            .next()
            .map(|c| c.is_ascii_uppercase())
            .unwrap_or(false)
        {
            entities.insert(cleaned.to_string());
        }
    }
    entities.into_iter().collect()
}

fn classify_domains(tokens: &[String]) -> Vec<ReasoningDomain> {
    let mut domains = Vec::new();
    if contains_any(
        tokens,
        &[
            "equation",
            "matrix",
            "vector",
            "linear",
            "polynomial",
            "group",
        ],
    ) {
        domains.push(ReasoningDomain::Algebra);
    }
    if contains_any(
        tokens,
        &[
            "triangle", "circle", "distance", "angle", "surface", "manifold",
        ],
    ) {
        domains.push(ReasoningDomain::Geometry);
    }
    if contains_any(
        tokens,
        &["derivative", "integral", "limit", "rate", "continuous"],
    ) {
        domains.push(ReasoningDomain::Calculus);
    }
    if contains_any(
        tokens,
        &["probability", "random", "expected", "bayes", "chance"],
    ) {
        domains.push(ReasoningDomain::Probability);
    }
    if contains_any(
        tokens,
        &["if", "then", "prove", "implies", "therefore", "not"],
    ) {
        domains.push(ReasoningDomain::Logic);
    }
    if contains_any(
        tokens,
        &["graph", "path", "algorithm", "sort", "search", "complexity"],
    ) {
        domains.push(ReasoningDomain::Algorithms);
    }
    if contains_any(
        tokens,
        &["force", "energy", "mass", "field", "quantum", "motion"],
    ) {
        domains.push(ReasoningDomain::Physics);
    }
    if contains_any(
        tokens,
        &["word", "sentence", "language", "grammar", "meaning"],
    ) {
        domains.push(ReasoningDomain::Language);
    }
    if contains_any(
        tokens,
        &["plan", "schedule", "goal", "constraint", "optimal"],
    ) {
        domains.push(ReasoningDomain::Planning);
    }
    if domains.is_empty() {
        domains.push(ReasoningDomain::Unknown);
    }
    dedupe_domains(&domains)
}

fn contains_any(tokens: &[String], needles: &[&str]) -> bool {
    needles
        .iter()
        .any(|needle| tokens.iter().any(|token| token == needle))
}

fn add_operator(
    frame: &mut ReasoningFrame,
    lambda_id: u16,
    name: &'static str,
    role: &'static str,
) {
    if !frame
        .operator_plan
        .iter()
        .any(|op| op.lambda_id == lambda_id)
    {
        frame.operator_plan.push(ReasoningOperatorCall {
            lambda_id,
            name,
            role,
        });
    }
}

fn operator_phase_rank(role: &str) -> u8 {
    match role {
        "parse" | "decompose" => 0,
        "search" | "plan" | "order" => 1,
        "compute" | "prove" | "model" | "fuse" | "bridge" => 2,
        "verify" => 3,
        _ => 4,
    }
}

fn add_unique(values: &mut Vec<String>, value: String) {
    if !values.contains(&value) {
        values.push(value);
    }
}

fn dedupe(values: &mut Vec<String>) {
    let mut seen = BTreeSet::new();
    values.retain(|value| seen.insert(value.clone()));
}

fn dedupe_domains(values: &[ReasoningDomain]) -> Vec<ReasoningDomain> {
    let mut seen = BTreeSet::new();
    values
        .iter()
        .filter(|domain| seen.insert((*domain).clone()))
        .cloned()
        .collect()
}

fn has_domain(frame: &ReasoningFrame, domain: ReasoningDomain) -> bool {
    frame.domains.contains(&domain)
}

fn push_trace(frame: &mut ReasoningFrame, event: &str) {
    add_unique(&mut frame.trace, event.to_string());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pipeline_builds_operator_plan_for_logic_algebra_problem() {
        let problem = ReasoningProblem {
            givens: vec![
                "If matrix A is invertible then equation Ax=b has a unique solution".to_string(),
                "Matrix A is invertible".to_string(),
            ],
            goal: "Prove equation Ax=b has a unique solution".to_string(),
        };

        let answer = run_deterministic_reasoning_pipeline(&problem).unwrap();
        assert!(answer.conclusion.contains("operator"));
        assert!(answer.support.iter().any(|s| s.contains("conditional")));
        assert!(answer
            .trace
            .iter()
            .any(|s| s == "L102_selected_operator_cover"));
    }

    #[test]
    fn contradiction_reducer_detects_statement_and_negation() {
        let problem = ReasoningProblem {
            givens: vec!["P".to_string(), "not P".to_string()],
            goal: "Prove P".to_string(),
        };

        let answer = run_deterministic_reasoning_pipeline(&problem).unwrap();
        assert!(!answer.unresolved.is_empty());
        assert!(answer.conclusion.contains("blocked"));
    }

    #[test]
    fn abstraction_reducer_is_idempotent() {
        let frame = ReasoningFrame {
            givens: vec![],
            goal: "goal".to_string(),
            tokens: vec!["a".to_string(), "a".to_string()],
            entities: vec!["A".to_string(), "A".to_string()],
            quantities: vec![],
            domains: vec![ReasoningDomain::Logic, ReasoningDomain::Logic],
            subgoals: vec!["s".to_string(), "s".to_string()],
            operator_plan: vec![
                ReasoningOperatorCall {
                    lambda_id: 101,
                    name: "a",
                    role: "decompose",
                },
                ReasoningOperatorCall {
                    lambda_id: 101,
                    name: "a",
                    role: "decompose",
                },
            ],
            lemmas: vec![],
            cases: vec![],
            contradictions: vec![],
            analogies: vec![],
            trace: vec![],
        };

        let once = AbstractionReducer.apply(&frame).unwrap();
        let twice = AbstractionReducer.apply(&once).unwrap();
        assert_eq!(once.tokens, twice.tokens);
        assert_eq!(once.operator_plan, twice.operator_plan);
        assert_eq!(once.domains, twice.domains);
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for ReasoningFrameBuilderLambda {}
