use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, Observable, Observation, SearchEngine,
};

// Carrier models
#[derive(Debug, Clone)]
pub struct SymbolicSequenceState {
    pub expression_repr: String,
    pub index_variable: String,
}

#[derive(Debug, Clone)]
pub struct ClosedFormState {
    pub origin_state: SymbolicSequenceState,
    pub closed_form_repr: String,
    pub algorithm_used: String,
}

// 1. HypergeometricIdGenerator
#[derive(Debug, Clone)]
pub struct HypergeometricIdGenerator;

impl CandidateGenerator<SymbolicSequenceState, Candidate<ClosedFormState>>
    for HypergeometricIdGenerator
{
    fn generate(&self, state: &SymbolicSequenceState) -> Vec<Candidate<ClosedFormState>> {
        let has_factorial = state.expression_repr.contains('!');

        if !has_factorial {
            return vec![Candidate::new(
                ClosedFormState {
                    origin_state: state.clone(),
                    closed_form_repr: "none".to_string(),
                    algorithm_used: "hypergeometric_lookup".to_string(),
                },
                Metadata::from_semantic("pattern_recognizer.hypergeometric_id")
                    .with("status", "out_of_domain_no_factorials"),
            )];
        }

        let form = ClosedFormState {
            origin_state: state.clone(),
            closed_form_repr: format!(
                "Hypergeometric_2F1(a, b; c; z) mapped from {}",
                state.expression_repr
            ),
            algorithm_used: "hypergeometric_database_lookup".to_string(),
        };

        vec![Candidate::new(
            form,
            Metadata::from_semantic("pattern_recognizer.hypergeometric_id")
                .with("method", "hypergeometric_id")
                .with_bool("identity_found", true),
        )]
    }
}

// 2. GosperAlgorithmGenerator
#[derive(Debug, Clone)]
pub struct GosperAlgorithmGenerator;

impl CandidateGenerator<SymbolicSequenceState, Candidate<ClosedFormState>>
    for GosperAlgorithmGenerator
{
    fn generate(&self, state: &SymbolicSequenceState) -> Vec<Candidate<ClosedFormState>> {
        let form = ClosedFormState {
            origin_state: state.clone(),
            closed_form_repr: format!("GosperSum({})", state.expression_repr),
            algorithm_used: "gosper".to_string(),
        };

        vec![Candidate::new(
            form,
            Metadata::from_semantic("pattern_recognizer.gosper_algorithm")
                .with("method", "gosper")
                .with("status", "summation_candidate_emitted"),
        )]
    }
}

// 3. ZeilbergerAlgorithmGenerator
#[derive(Debug, Clone)]
pub struct ZeilbergerAlgorithmGenerator;

impl CandidateGenerator<SymbolicSequenceState, Candidate<ClosedFormState>>
    for ZeilbergerAlgorithmGenerator
{
    fn generate(&self, state: &SymbolicSequenceState) -> Vec<Candidate<ClosedFormState>> {
        let form = ClosedFormState {
            origin_state: state.clone(),
            closed_form_repr: format!("ZeilbergerRecurrence({})", state.expression_repr),
            algorithm_used: "zeilberger".to_string(),
        };

        vec![Candidate::new(
            form,
            Metadata::from_semantic("pattern_recognizer.zeilberger")
                .with("method", "zeilberger")
                .with("status", "recurrence_relation_candidate_emitted"),
        )]
    }
}

// 4. ExpressionSimplificationObserver
#[derive(Debug, Clone)]
pub struct ExpressionSimplificationObserver;

impl Observable<SymbolicSequenceState> for ExpressionSimplificationObserver {
    fn observe(&self, state: &SymbolicSequenceState) -> Observation {
        let complexity_heuristic = state.expression_repr.len();

        Observation::from("diagnostic.expression_complexity")
            .with_usize("symbolic_length", complexity_heuristic)
            .with(
                "contains_hypergeometric_terms",
                if state.expression_repr.contains('!') {
                    "true"
                } else {
                    "false"
                },
            )
    }
}

// 5. ClosedFormEngine
pub struct ClosedFormEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<SymbolicSequenceState, Candidate<ClosedFormState>>>>,
}

impl SearchEngine<SymbolicSequenceState, Candidate<ClosedFormState>> for ClosedFormEngine {
    fn expand(&self, state: &SymbolicSequenceState) -> Vec<Candidate<ClosedFormState>> {
        let mut candidates = Vec::new();
        for gen in &self.generators {
            candidates.extend(gen.generate(state));
        }
        candidates
    }
}
