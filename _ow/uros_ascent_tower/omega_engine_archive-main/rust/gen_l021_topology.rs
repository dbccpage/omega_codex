use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct TopologicalSpaceState {
    pub space_repr: String,
}

#[derive(Debug, Clone)]
pub struct StructureProposalState {
    pub origin_state: TopologicalSpaceState,
    pub identified_structure: String,
}

// 1. CompactnessEvidenceGenerator
#[derive(Debug, Clone)]
pub struct CompactnessEvidenceGenerator;

impl CandidateGenerator<TopologicalSpaceState, Candidate<StructureProposalState>>
    for CompactnessEvidenceGenerator
{
    fn generate(&self, state: &TopologicalSpaceState) -> Vec<Candidate<StructureProposalState>> {
        // Output hypothesis regarding compactness WITHOUT verifying it externally
        vec![Candidate::new(
            StructureProposalState {
                origin_state: state.clone(),
                identified_structure: format!("CompactnessHypothesis({})", state.space_repr),
            },
            Metadata::from_semantic("topological_construction.compactness_test")
                .with("method", "open_cover_finiteness_proposal")
                .with_bool("compactness_evidence", true),
        )]
    }
}

// 2. HausdorffConditionGenerator
#[derive(Debug, Clone)]
pub struct HausdorffConditionGenerator;

impl CandidateGenerator<TopologicalSpaceState, Candidate<StructureProposalState>>
    for HausdorffConditionGenerator
{
    fn generate(&self, state: &TopologicalSpaceState) -> Vec<Candidate<StructureProposalState>> {
        vec![Candidate::new(
            StructureProposalState {
                origin_state: state.clone(),
                identified_structure: format!("HausdorffHypothesis({})", state.space_repr),
            },
            Metadata::from_semantic("topological_construction.hausdorff_condition")
                .with("method", "point_separation_proposal")
                .with_bool("hausdorff_evidence", true),
        )]
    }
}

pub struct TopologyEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<TopologicalSpaceState, Candidate<StructureProposalState>>>>,
}

impl SearchEngine<TopologicalSpaceState, Candidate<StructureProposalState>> for TopologyEngine {
    fn expand(&self, state: &TopologicalSpaceState) -> Vec<Candidate<StructureProposalState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
