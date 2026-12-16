
pub mod ablation;
pub mod basis;
pub mod entropy;
pub mod evolution;
pub mod state;

pub use ablation::{AblationResult, FragmentImportance};
pub use basis::{
    fragment_basis_from_morphism, FragmentBasis, FragmentCategory, PromptFragment,
    PromptRealization,
};
pub use entropy::{EntropyTracker, QuipPhase};
pub use evolution::{
    decoherence, kraus_verdict_evolution, kraus_verdict_penalization, rotation_away_from_subspace,
    rotation_toward_subspace, spectral_sharpen, verdict_to_unitary,
};
pub use state::QuipState;

pub fn apply_verdict_evolution(
    state: &mut QuipState,
    indices: &[usize],
    _theta: f64, // reserved for off-diagonal structure
    boost_strength: f64,
) {
    state.apply_verdict_evolution(indices, boost_strength);
}

pub fn apply_verdict_penalization(
    state: &mut QuipState,
    indices: &[usize],
    _theta: f64, // reserved
    penalty_strength: f64,
) {
    state.apply_verdict_penalization(indices, penalty_strength);
}

pub fn apply_decoherence(state: &mut QuipState, mix_rate: f64) {
    state.apply_decoherence(mix_rate);
}
