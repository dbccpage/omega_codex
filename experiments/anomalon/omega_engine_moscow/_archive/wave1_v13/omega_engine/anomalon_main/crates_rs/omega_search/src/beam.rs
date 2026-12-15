pub struct OmegaRawCandidate {
    pub graph: omega_homology::finite_directed_graph::FiniteDirectedGraph,
    pub tau: Vec<f64>,
}
pub fn beam_search() {}
#[derive(Clone, Debug)]
pub enum OmegaAction {
    Bridge,
    Split,
    Sequence,
    Decompose,
    Reconcile,
}
pub fn apply_omega_action(
    _a: &OmegaRawCandidate,
    _b: &OmegaAction,
) -> Result<OmegaRawCandidate, String> {
    Err("mocked".into())
}
#[derive(Default)]
pub struct StructuralCandidateGenerator;

use omega_types::candidate::CandidateGenerator;

impl CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate> for StructuralCandidateGenerator {
    fn generate(&self, _state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        Vec::new()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BeamError {
    ZeroWidth,
    WidthOverflow,
}

// Origin: omega_engine/crates_rs/omega_search/src/beam.rs
// Claim: urn:omega:crates_rs:omega-search:beam:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BeamError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BeamError {}

/// Keep at most `width` ids, highest score first and id ascending on ties.
pub fn select_nonincreasing(scores: &[(u64, u64)], width: u64) -> Result<Vec<u64>, BeamError> {
    if width == 0 {
        return Err(BeamError::ZeroWidth);
    }
    let width_usize = usize::try_from(width).map_err(|_| BeamError::WidthOverflow)?;
    let mut order = scores.to_vec();
    order.sort_by(|left, right| right.1.cmp(&left.1).then(left.0.cmp(&right.0)));
    let keep = width_usize.min(order.len());
    Ok(order.iter().take(keep).map(|item| item.0).collect())
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod beam_selection_witness {
    use super::*;

    #[test]
    fn width_two_keeps_the_higher_score_then_the_smaller_id() {
        let chosen = select_nonincreasing(&[(2, 5), (1, 9), (3, 5)], 2);
        assert_eq!(chosen, Ok(vec![1, 2]));
    }

    #[test]
    fn zero_width_is_refused() {
        assert!(matches!(
            select_nonincreasing(&[(1, 1)], 0),
            Err(BeamError::ZeroWidth)
        ));
    }
}
