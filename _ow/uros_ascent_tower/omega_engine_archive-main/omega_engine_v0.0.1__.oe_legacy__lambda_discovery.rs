
use super::lambda_sandbox::{SandboxEvaluator, SandboxReport};
use crate::ascent::lambdas::l161::structcat::Genome;
use crate::omega_engine::omega_engine_trace::EpistemicTrace;
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct LambdaProposal {
    pub proposed_id: String,
    pub genome: Genome,
    pub frequency: usize,
    pub estimated_fidelity: f64,
}

pub struct StructuralLambdaDiscovery {
    min_frequency: usize,
    min_length: usize,
    max_length: usize,
}

impl Default for StructuralLambdaDiscovery {
    fn default() -> Self {
        Self {
            min_frequency: 5,
            min_length: 2,
            max_length: 5,
        }
    }
}

impl StructuralLambdaDiscovery {
    pub fn new(min_freq: usize, min_len: usize, max_len: usize) -> Self {
        Self {
            min_frequency: min_freq,
            min_length: min_len,
            max_length: max_len,
        }
    }

    pub fn mine_traces(&self, traces: &[&EpistemicTrace]) -> Vec<LambdaProposal> {

        let mut ngram_counts: HashMap<Vec<String>, usize> = HashMap::new();
        let mut ngram_scores: HashMap<Vec<String>, f64> = HashMap::new();

        for trace in traces {
            let sbe = trace.outcome.sbe_score;
            if sbe < 0.8 {
                continue;
            }

            let sequence: Vec<String> = trace.raw_phases.iter().map(|p| p.agent.clone()).collect();

            for length in self.min_length..=self.max_length {
                if sequence.len() < length {
                    continue;
                }

                for window in sequence.windows(length) {
                    let motif = window.to_vec();
                    *ngram_counts.entry(motif.clone()).or_insert(0) += 1;

                    let entry = ngram_scores.entry(motif.clone()).or_insert(0.0);
                    *entry += sbe;
                }
            }
        }

        let mut proposals = Vec::new();

        for (motif, count) in ngram_counts {
            if count >= self.min_frequency {
                let total_score = ngram_scores.get(&motif).unwrap_or(&0.0);
                let avg_score = total_score / (count as f64);

                proposals.push(LambdaProposal {
                    proposed_id: format!("motif_{}", motif.join("_")),
                    genome: Genome {
                        genes: motif.clone(),
                        generation: 0,
                        birth_fitness: avg_score,
                    },
                    frequency: count,
                    estimated_fidelity: avg_score,
                });
            }
        }

        proposals.sort_by(|a, b| {
            b.estimated_fidelity
                .partial_cmp(&a.estimated_fidelity)
                .unwrap_or(std::cmp::Ordering::Equal)
                .then(b.frequency.cmp(&a.frequency))
        });

        proposals
    }

    pub fn evaluate_proposal(
        &self,
        proposal: &LambdaProposal,
        evaluator: &impl SandboxEvaluator,
    ) -> Option<SandboxReport> {
        let report = evaluator.evaluate_genome(&proposal.proposed_id, &proposal.genome.genes);
        if report.meets_survival_threshold() {
            Some(report)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::{SandboxEvaluator, SandboxReport};
    use crate::omega_engine::omega_engine_trace::EpistemicTrace;

    fn make_trace(sbe_score: f64, agents: &[&str]) -> EpistemicTrace {
        let phases: Vec<serde_json::Value> = agents
            .iter()
            .enumerate()
            .map(|(i, agent)| {
                serde_json::json!({
                    "iteration": 1,
                    "round_label": format!("round_{}", i),
                    "phase": "generate",
                    "agent": agent,
                    "output_summary": "test output",
                    "flags": {}
                })
            })
            .collect();

        let trace_json = serde_json::json!({
            "morphism_id": "test_morph",
            "problem_id": "test_prob",
            "generation": 1,
            "timestamp": "2026-03-17T00:00:00Z",
            "geometry": {
                "morphism_type": "Compute",
                "prompt_class": "Simple",
                "entropy": 0.5,
                "coherence": 0.8,
                "decidability": 0.9,
                "cost": 0.2,
                "novelty": 0.3,
                "intent_clarity": 0.85,
                "hostility": 0.0
            },
            "signature": {
                "domain": "test_domain",
                "operation": "derive",
                "tier": 3
            },
            "outcome": {
                "morphism_id": "test_morph",
                "problem_id": "test_prob",
                "sbe_score": sbe_score,
                "verdict": {
                    "Falsified": {
                        "reason": "test",
                        "primary_trap": null,
                        "known_dead_ends": [],
                        "uncertainty_statement": "none"
                    }
                },
                "alerts": [],
                "rounds_used": 3,
                "human_validated": false,
                "timestamp": "2026-03-17T00:00:00Z",
                "epistemic_cost": 0.1,
                "purity": 0.9,
                "fidelity": 0.85
            },
            "phases": phases
        });

        serde_json::from_value(trace_json).expect("Failed to deserialize test EpistemicTrace")
    }

    struct MockEvaluator {
        passes_threshold: bool,
    }

    impl MockEvaluator {
        fn passing() -> Self {
            Self {
                passes_threshold: true,
            }
        }

        fn failing() -> Self {
            Self {
                passes_threshold: false,
            }
        }
    }

    impl SandboxEvaluator for MockEvaluator {
        fn evaluate_code(&self, candidate_id: &str, _code_body: &str) -> SandboxReport {
            SandboxReport {
                candidate_id: candidate_id.to_string(),
                execution_success: self.passes_threshold,
                runtime_ms: 10.0,
                memory_overhead_kb: 128.0,
                coherence_l1_norm: if self.passes_threshold { 1.0 } else { 15.0 },
                determinism_score: if self.passes_threshold { 1.0 } else { 0.5 },
                error_trace: None,
            }
        }

        fn evaluate_genome(&self, candidate_id: &str, _genome: &[String]) -> SandboxReport {
            SandboxReport {
                candidate_id: candidate_id.to_string(),
                execution_success: self.passes_threshold,
                runtime_ms: 10.0,
                memory_overhead_kb: 128.0,
                coherence_l1_norm: if self.passes_threshold { 1.0 } else { 15.0 },
                determinism_score: if self.passes_threshold { 1.0 } else { 0.5 },
                error_trace: None,
            }
        }
    }

    #[test]
    fn test_default_discovery_params() {
        let discovery = StructuralLambdaDiscovery::default();
        assert_eq!(discovery.min_frequency, 5);
        assert_eq!(discovery.min_length, 2);
        assert_eq!(discovery.max_length, 5);
    }

    #[test]
    fn test_mine_empty_traces() {
        let discovery = StructuralLambdaDiscovery::default();
        let traces: Vec<&EpistemicTrace> = vec![];
        let proposals = discovery.mine_traces(&traces);
        assert!(
            proposals.is_empty(),
            "Empty input should yield empty proposals"
        );
    }

    #[test]
    fn test_mine_traces_filters_low_sbe() {
        let discovery = StructuralLambdaDiscovery::new(1, 2, 3);
        let trace1 = make_trace(0.5, &["monkey", "jester", "sentinel"]);
        let trace2 = make_trace(0.7, &["monkey", "jester", "sentinel"]);
        let trace3 = make_trace(0.79, &["monkey", "jester", "sentinel"]);

        let traces: Vec<&EpistemicTrace> = vec![&trace1, &trace2, &trace3];
        let proposals = discovery.mine_traces(&traces);

        assert!(
            proposals.is_empty(),
            "All traces with sbe_score < 0.8 should be filtered out"
        );
    }

    #[test]
    fn test_mine_traces_extracts_ngrams() {
        let discovery = StructuralLambdaDiscovery::new(1, 2, 3);

        let trace = make_trace(0.9, &["monkey", "jester", "sentinel"]);
        let traces: Vec<&EpistemicTrace> = vec![&trace];
        let proposals = discovery.mine_traces(&traces);

        assert!(
            !proposals.is_empty(),
            "Should extract n-gram proposals from valid trace"
        );

        let has_2gram = proposals.iter().any(|p| p.genome.genes.len() == 2);
        let has_3gram = proposals.iter().any(|p| p.genome.genes.len() == 3);
        assert!(has_2gram, "Should find 2-gram motifs");
        assert!(has_3gram, "Should find 3-gram motifs");
    }

    #[test]
    fn test_mine_traces_frequency_filter() {
        let discovery = StructuralLambdaDiscovery::new(3, 2, 3);

        let trace1 = make_trace(0.85, &["alpha", "beta"]);
        let trace2 = make_trace(0.90, &["alpha", "beta"]);

        let traces: Vec<&EpistemicTrace> = vec![&trace1, &trace2];
        let proposals = discovery.mine_traces(&traces);

        assert!(
            proposals.is_empty(),
            "Motifs below min_frequency should be excluded"
        );
    }

    #[test]
    fn test_mine_traces_sorted_by_fidelity() {
        let discovery = StructuralLambdaDiscovery::new(1, 2, 2);

        let trace1 = make_trace(0.95, &["high", "fidelity"]);
        let trace2 = make_trace(0.82, &["low", "fidelity"]);

        let traces: Vec<&EpistemicTrace> = vec![&trace1, &trace2];
        let proposals = discovery.mine_traces(&traces);

        assert!(proposals.len() >= 2, "Should have at least 2 proposals");

        for i in 1..proposals.len() {
            assert!(
                proposals[i - 1].estimated_fidelity >= proposals[i].estimated_fidelity,
                "Proposals should be sorted descending by fidelity: {} < {}",
                proposals[i - 1].estimated_fidelity,
                proposals[i].estimated_fidelity
            );
        }

        assert!(
            proposals[0].estimated_fidelity > 0.9,
            "First proposal should have high fidelity"
        );
    }

    #[test]
    fn test_evaluate_proposal_passing() {
        let discovery = StructuralLambdaDiscovery::default();
        let evaluator = MockEvaluator::passing();

        let proposal = LambdaProposal {
            proposed_id: "test_proposal".to_string(),
            genome: Genome {
                genes: vec!["alpha".to_string(), "beta".to_string()],
                generation: 0,
                birth_fitness: 0.9,
            },
            frequency: 5,
            estimated_fidelity: 0.9,
        };

        let result = discovery.evaluate_proposal(&proposal, &evaluator);
        assert!(
            result.is_some(),
            "Passing evaluator should return Some(report)"
        );

        let report = result.unwrap();
        assert!(report.execution_success);
        assert!(report.meets_survival_threshold());
    }

    #[test]
    fn test_evaluate_proposal_failing() {
        let discovery = StructuralLambdaDiscovery::default();
        let evaluator = MockEvaluator::failing();

        let proposal = LambdaProposal {
            proposed_id: "test_proposal".to_string(),
            genome: Genome {
                genes: vec!["alpha".to_string(), "beta".to_string()],
                generation: 0,
                birth_fitness: 0.9,
            },
            frequency: 5,
            estimated_fidelity: 0.9,
        };

        let result = discovery.evaluate_proposal(&proposal, &evaluator);
        assert!(result.is_none(), "Failing evaluator should return None");
    }
}
