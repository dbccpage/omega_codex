use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l031_abstract_algebra::AlgebraicStructuralState;

#[derive(Debug, Clone)]
pub struct DerivedFunctorCandidateState {
    pub basic_module: AlgebraicStructuralState,
    pub complex_repr: String,
}

#[derive(Debug, Clone)]
pub struct SpectralSequenceCandidateGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<DerivedFunctorCandidateState>>
    for SpectralSequenceCandidateGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<DerivedFunctorCandidateState>> {
        vec![Candidate::new(
            DerivedFunctorCandidateState {
                basic_module: state.clone(),
                complex_repr: "E2_Page_SpectralSequence".to_string(),
            },
            Metadata::from_semantic("derived_functor.spectral_sequence")
                .with("method", "generates_filtered_complex_candidates")
                .with("observation", "exact_couple_generated"),
        )]
    }
}

#[derive(Debug, Clone)]
pub struct DerivedCategoryConstructionGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<DerivedFunctorCandidateState>>
    for DerivedCategoryConstructionGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<DerivedFunctorCandidateState>> {
        vec![Candidate::new(
            DerivedFunctorCandidateState {
                basic_module: state.clone(),
                complex_repr: "DerivedCategory_D(A)".to_string(),
            },
            Metadata::from_semantic("derived_functor.derived_category")
                .with("method", "category_localization_proposal")
                .with("assumption_tag", "abelian_category"),
        )]
    }
}

pub struct HomologicalAlgebraEngine {
    pub generators: Vec<
        Box<
            dyn CandidateGenerator<
                AlgebraicStructuralState,
                Candidate<DerivedFunctorCandidateState>,
            >,
        >,
    >,
}

impl SearchEngine<AlgebraicStructuralState, Candidate<DerivedFunctorCandidateState>>
    for HomologicalAlgebraEngine
{
    fn expand(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<DerivedFunctorCandidateState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
