use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l031_abstract_algebra::AlgebraicStructuralState;

#[derive(Debug, Clone)]
pub struct ArithmeticFunctionGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for ArithmeticFunctionGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<AlgebraicStructuralState>> {
        vec![Candidate::new(
            AlgebraicStructuralState {
                base_set: format!("DirichletSeries({})", state.base_set),
                operations: vec!["analytic_continuation".to_string()],
            },
            Metadata::from_semantic("arithmetic_function.dirichlet_series")
                .with("method", "proposes_prime_structure")
                .with("observation", "number_field_embedded"),
        )]
    }
}

pub struct NumberTheoryEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>>,
    >,
}

impl SearchEngine<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for NumberTheoryEngine
{
    fn expand(&self, state: &AlgebraicStructuralState) -> Vec<Candidate<AlgebraicStructuralState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
