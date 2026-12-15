use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::SearchEngine;

#[derive(Debug, Clone)]
pub struct CategoryState {
    pub objects: String,
    pub morphisms: String,
}

#[derive(Debug, Clone)]
pub struct CompositionalTransformState {
    pub origin_category: CategoryState,
    pub transformed_repr: String,
}

#[derive(Debug, Clone)]
pub struct YonedaTransformGenerator;

impl CandidateGenerator<CategoryState, CompositionalTransformState> for YonedaTransformGenerator {
    fn generate(&self, state: &CategoryState) -> Vec<CompositionalTransformState> {
        vec![CompositionalTransformState {
            origin_category: state.clone(),
            transformed_repr: "YonedaEmbeddingCandidate".to_string(),
        }]
    }
}

pub struct CategoryTheoryEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<CategoryState, CompositionalTransformState>>>,
}

impl SearchEngine<CategoryState, CompositionalTransformState> for CategoryTheoryEngine {
    fn expand(&self, state: &CategoryState) -> Vec<CompositionalTransformState> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
