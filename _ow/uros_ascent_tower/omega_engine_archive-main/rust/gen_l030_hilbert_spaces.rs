use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l015_lebesgue_integration::IntegrationTransformState;

#[derive(Debug, Clone)]
pub struct InnerProductSpaceState {
    pub origin_integral: IntegrationTransformState,
    pub basis_repr: String,
}

// 1. OrthonormalBasisGenerator
#[derive(Debug, Clone)]
pub struct OrthonormalBasisGenerator;

impl CandidateGenerator<IntegrationTransformState, Candidate<InnerProductSpaceState>>
    for OrthonormalBasisGenerator
{
    fn generate(
        &self,
        state: &IntegrationTransformState,
    ) -> Vec<Candidate<InnerProductSpaceState>> {
        vec![Candidate::new(
            InnerProductSpaceState {
                origin_integral: state.clone(),
                basis_repr: "L2_HilbertBasis".to_string(),
            },
            Metadata::from_semantic("inner_product_space.hilbert")
                .with("method", "basis_projection_transform")
                .with_bool("completeness_observed", true),
        )]
    }
}

pub struct HilbertSpacesEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<IntegrationTransformState, Candidate<InnerProductSpaceState>>>,
    >,
}

impl SearchEngine<IntegrationTransformState, Candidate<InnerProductSpaceState>>
    for HilbertSpacesEngine
{
    fn expand(&self, state: &IntegrationTransformState) -> Vec<Candidate<InnerProductSpaceState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
