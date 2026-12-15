//! Deterministic distributed candidate-evaluation coordinator.
//!
//! Models candidate evaluation sharding.
//!
//! v0.4 changes:
//! - WorkerId imported from shared distributed_ids module
//! - Typed DistributedEvaluationError (replaces String)
//! - NaN-safe scoring: invalid verdicts get f64::NEG_INFINITY
//! - validate_worker_ids from shared module (no duplication)

use super::identity::{validate_worker_ids, WorkerId, WorkerIdError};
use crate::obstruction_engine::runtime::obstruction_runtime::{
    obstruction_score, Candidate, EvaluatedCandidate, ObstructionEvaluator, ObstructionFunctional,
    ObstructionMetrics, ObstructionVerdict, ScoreWeights,
};

// ─── Typed Errors ──────────────────────────────────────────────

/// Errors from distributed candidate evaluation coordination.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DistributedEvaluationError {
    /// No worker IDs provided.
    NoWorkers,
    /// A worker ID is empty or whitespace-only.
    EmptyWorkerId,
    /// Two or more workers share the same ID.
    DuplicateWorkerId(String),
    /// Parent metrics are non-finite or out of valid range.
    InvalidParentMetrics,
    /// Score weights are invalid (non-finite or negative).
    InvalidScoreWeights(String),
}

impl std::fmt::Display for DistributedEvaluationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoWorkers => write!(f, "at least one worker is required"),
            Self::EmptyWorkerId => write!(f, "worker IDs must be nonempty"),
            Self::DuplicateWorkerId(id) => write!(f, "duplicate worker ID: {id}"),
            Self::InvalidParentMetrics => write!(f, "parent metrics are invalid"),
            Self::InvalidScoreWeights(msg) => write!(f, "invalid score weights: {msg}"),
        }
    }
}

impl std::error::Error for DistributedEvaluationError {}

impl From<WorkerIdError> for DistributedEvaluationError {
    fn from(error: WorkerIdError) -> Self {
        match error {
            WorkerIdError::NoWorkers => Self::NoWorkers,
            WorkerIdError::Empty => Self::EmptyWorkerId,
            WorkerIdError::Duplicate(id) => Self::DuplicateWorkerId(id),
        }
    }
}

// ─── Distributed Candidate Evaluation ──────────────────────────

/// Candidate evaluations assigned to one worker shard.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct CandidateEvaluationShard<S> {
    pub worker_id: WorkerId,
    pub evaluated: Vec<EvaluatedCandidate<S>>,
}

/// Deterministically partitions candidate evaluation across worker IDs.
///
/// This function is intentionally synchronous. It defines the same contract a
/// networked coordinator must preserve: deterministic assignment, externalized
/// metric computation, explicit verdicts, and retained rejected candidates.
///
/// Candidate ordering within each shard is deterministic and round-robin from
/// the original candidate ordering.
pub fn evaluate_candidates_distributed<S, F, E>(
    worker_ids: &[WorkerId],
    parent_metrics: &ObstructionMetrics,
    candidates: Vec<Candidate<S>>,
    functional: &F,
    evaluator: &E,
    weights: ScoreWeights,
) -> Result<Vec<CandidateEvaluationShard<S>>, DistributedEvaluationError>
where
    S: Clone,
    F: ObstructionFunctional<S>,
    E: ObstructionEvaluator,
{
    // Validate worker IDs via shared module, map to typed errors.
    validate_worker_ids(worker_ids)?;

    weights
        .validate()
        .map_err(|e| DistributedEvaluationError::InvalidScoreWeights(e.to_string()))?;

    if !parent_metrics.is_valid() {
        return Err(DistributedEvaluationError::InvalidParentMetrics);
    }

    let mut shards = worker_ids
        .iter()
        .map(|worker_id| CandidateEvaluationShard {
            worker_id: worker_id.clone(),
            evaluated: Vec::new(),
        })
        .collect::<Vec<_>>();

    for (index, candidate) in candidates.into_iter().enumerate() {
        let metrics = functional.compute(&candidate.state);
        let verdict = evaluator.decide(parent_metrics, &metrics);

        // NaN-safe scoring: invalid verdicts get NEG_INFINITY instead of NaN.
        let score = match verdict {
            ObstructionVerdict::Invalid => f64::NEG_INFINITY,
            _ => obstruction_score(&metrics, weights),
        };

        let shard_index = index % shards.len();

        shards[shard_index].evaluated.push(EvaluatedCandidate {
            candidate_index: index,
            candidate,
            metrics,
            verdict,
            score,
        });
    }

    Ok(shards)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::runtime::obstruction_runtime::{
        DefaultObstructionEvaluator, ObstructionThresholds, ObstructionVerdict,
    };

    #[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
    struct State {
        metrics: ObstructionMetrics,
    }

    struct Functional;

    impl ObstructionFunctional<State> for Functional {
        fn compute(&self, state: &State) -> ObstructionMetrics {
            state.metrics.clone()
        }
    }

    fn evaluator() -> DefaultObstructionEvaluator {
        DefaultObstructionEvaluator::try_new(ObstructionThresholds {
            phi_tol: 1e-9,
            gamma2_threshold: 1.0,
            gamma2_delta_threshold: 0.5,
            noether_drift_threshold: 0.25,
            xi_threshold: 0.25,
        })
        .unwrap()
    }

    // ─── Candidate Evaluation Tests ──────────────────────

    #[test]
    fn candidate_evaluation_is_partitioned_across_workers() {
        let workers = vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w2")];
        let parent = ObstructionMetrics::new(1.0, 0.1, 0.9);
        let candidates = vec![
            Candidate::new(
                State { metrics: ObstructionMetrics::new(0.8, 0.1, 0.9) },
                "accept", "accepted descent",
            ),
            Candidate::new(
                State { metrics: ObstructionMetrics::new(0.2, 9.0, 0.9) },
                "oscillate", "stability probe",
            ),
            Candidate::new(
                State { metrics: ObstructionMetrics::new(1.2, 0.1, 0.9) },
                "reject", "non-descent probe",
            ),
        ];

        let shards = evaluate_candidates_distributed(
            &workers, &parent, candidates, &Functional, &evaluator(), ScoreWeights::default(),
        ).unwrap();

        let verdicts: Vec<_> = shards.iter()
            .flat_map(|s| s.evaluated.iter().map(|c| c.verdict))
            .collect();

        assert_eq!(shards.len(), 2);
        assert_eq!(shards[0].evaluated.len(), 2);
        assert_eq!(shards[1].evaluated.len(), 1);
        assert!(verdicts.contains(&ObstructionVerdict::Accept));
        assert!(verdicts.contains(&ObstructionVerdict::Oscillatory));
        assert!(verdicts.contains(&ObstructionVerdict::Reject));
    }

    #[test]
    fn candidate_evaluation_rejects_no_workers() {
        let result = evaluate_candidates_distributed::<State, _, _>(
            &[],
            &ObstructionMetrics::new(1.0, 0.1, 0.9),
            vec![],
            &Functional,
            &evaluator(),
            ScoreWeights::default(),
        );
        assert!(matches!(result, Err(DistributedEvaluationError::NoWorkers)));
    }

    #[test]
    fn candidate_evaluation_rejects_invalid_parent() {
        let workers = vec![WorkerId::new_unchecked("w1")];
        let result = evaluate_candidates_distributed::<State, _, _>(
            &workers,
            &ObstructionMetrics::new(f64::NAN, 0.1, 0.9),
            vec![],
            &Functional,
            &evaluator(),
            ScoreWeights::default(),
        );
        assert!(matches!(
            result,
            Err(DistributedEvaluationError::InvalidParentMetrics)
        ));
    }

    #[test]
    fn candidate_evaluation_rejects_duplicate_workers() {
        let workers = vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w1")];
        let result = evaluate_candidates_distributed::<State, _, _>(
            &workers,
            &ObstructionMetrics::new(1.0, 0.1, 0.9),
            vec![],
            &Functional,
            &evaluator(),
            ScoreWeights::default(),
        );
        assert!(matches!(
            result,
            Err(DistributedEvaluationError::DuplicateWorkerId(_))
        ));
    }

    #[test]
    fn distributed_evaluation_preserves_candidate_indices() {
        let workers = vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w2")];
        let parent = ObstructionMetrics::new(1.0, 0.1, 0.9);

        let candidates = vec![
            Candidate::new(State { metrics: ObstructionMetrics::new(0.9, 0.1, 0.9) }, "a", "a"),
            Candidate::new(State { metrics: ObstructionMetrics::new(0.8, 0.1, 0.9) }, "b", "b"),
            Candidate::new(State { metrics: ObstructionMetrics::new(0.7, 0.1, 0.9) }, "c", "c"),
        ];

        let shards = evaluate_candidates_distributed(
            &workers,
            &parent,
            candidates,
            &Functional,
            &evaluator(),
            ScoreWeights::default(),
        )
        .unwrap();

        let mut indices: Vec<_> = shards
            .iter()
            .flat_map(|s| s.evaluated.iter().map(|e| e.candidate_index))
            .collect();

        indices.sort_unstable();
        assert_eq!(indices, vec![0, 1, 2]);
    }

    #[test]
    fn candidate_evaluation_rejects_invalid_score_weights() {
        let workers = vec![WorkerId::new_unchecked("w1")];
        let parent = ObstructionMetrics::new(1.0, 0.1, 0.9);

        let weights = ScoreWeights {
            lambda_gamma: f64::NAN,
            lambda_xi: 0.25,
        };

        let result = evaluate_candidates_distributed::<State, _, _>(
            &workers,
            &parent,
            vec![],
            &Functional,
            &evaluator(),
            weights,
        );

        assert!(matches!(
            result,
            Err(DistributedEvaluationError::InvalidScoreWeights(_))
        ));
    }

    #[test]
    fn invalid_child_metrics_get_neg_infinity_score() {
        let workers = vec![WorkerId::new_unchecked("w1")];
        let parent = ObstructionMetrics::new(1.0, 0.1, 0.9);

        let candidates = vec![Candidate::new(
            State {
                metrics: ObstructionMetrics::new(f64::NAN, 0.1, 0.9),
            },
            "bad",
            "bad metrics",
        )];

        let shards = evaluate_candidates_distributed(
            &workers,
            &parent,
            candidates,
            &Functional,
            &evaluator(),
            ScoreWeights::default(),
        )
        .unwrap();

        let evaluated = &shards[0].evaluated[0];
        assert_eq!(evaluated.verdict, ObstructionVerdict::Invalid);
        assert_eq!(evaluated.score, f64::NEG_INFINITY);
    }
}
