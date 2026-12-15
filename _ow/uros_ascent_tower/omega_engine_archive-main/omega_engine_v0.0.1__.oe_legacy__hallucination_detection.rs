
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy)]
pub struct PredictionOutcome {
    pub confidence: f64,
    pub outcome: f64,
}

#[derive(Debug, Clone)]
pub struct BrierDecomposition {
    pub brier_score: f64,
    pub reliability: f64,
    pub resolution: f64,
    pub uncertainty: f64,
    pub n_bins: usize,
}

pub fn brier_score(predictions: &[PredictionOutcome]) -> f64 {
    match predictions.is_empty() {
        true => 0.0,
        false => {
            let sum: f64 = predictions
                .iter()
                .map(|po| (po.confidence - po.outcome).powi(2))
                .sum();
            sum / predictions.len() as f64
        }
    }
}

pub fn brier_decomposition(predictions: &[PredictionOutcome], n_bins: usize) -> BrierDecomposition {
    let n = predictions.len().max(1) as f64;
    let base_rate: f64 = predictions.iter().map(|po| po.outcome).sum::<f64>() / n;
    let uncertainty = base_rate * (1.0 - base_rate);

    let bins: Vec<Vec<&PredictionOutcome>> = (0..n_bins)
        .map(|k| {
            let lo = k as f64 / n_bins as f64;
            let hi = (k + 1) as f64 / n_bins as f64;
            predictions
                .iter()
                .filter(|po| po.confidence >= lo && (po.confidence < hi || k == n_bins - 1))
                .collect()
        })
        .collect();

    let (reliability, resolution) = bins
        .iter()
        .map(|bin| match bin.is_empty() {
            true => (0.0, 0.0),
            false => {
                let n_k = bin.len() as f64;
                let weight = n_k / n;
                let mean_conf = bin.iter().map(|po| po.confidence).sum::<f64>() / n_k;
                let freq = bin.iter().map(|po| po.outcome).sum::<f64>() / n_k;
                let rel = weight * (mean_conf - freq).powi(2);
                let res = weight * (freq - base_rate).powi(2);
                (rel, res)
            }
        })
        .fold((0.0, 0.0), |(r, s), (ri, si)| (r + ri, s + si));

    BrierDecomposition {
        brier_score: brier_score(predictions),
        reliability,
        resolution,
        uncertainty,
        n_bins,
    }
}

pub fn expected_calibration_error(predictions: &[PredictionOutcome], n_bins: usize) -> f64 {
    let n = predictions.len().max(1) as f64;

    (0..n_bins)
        .map(|k| {
            let lo = k as f64 / n_bins as f64;
            let hi = (k + 1) as f64 / n_bins as f64;
            let bin: Vec<&PredictionOutcome> = predictions
                .iter()
                .filter(|po| po.confidence >= lo && (po.confidence < hi || k == n_bins - 1))
                .collect();
            match bin.is_empty() {
                true => 0.0,
                false => {
                    let n_k = bin.len() as f64;
                    let acc = bin.iter().map(|po| po.outcome).sum::<f64>() / n_k;
                    let conf = bin.iter().map(|po| po.confidence).sum::<f64>() / n_k;
                    (n_k / n) * (acc - conf).abs()
                }
            }
        })
        .sum()
}

#[derive(Debug, Clone)]
pub struct ModelResponse {
    pub id: usize,
    pub claims: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ConsistencyAnalysis {
    pub n_responses: usize,
    pub agreement_matrix: Vec<Vec<f64>>,
    pub mean_agreement: f64,
    pub n_clusters: usize,
    pub has_circular_contradiction: bool,
}

fn claim_agreement(a: &ModelResponse, b: &ModelResponse) -> f64 {
    let set_a: std::collections::BTreeSet<&String> = a.claims.iter().collect();
    let set_b: std::collections::BTreeSet<&String> = b.claims.iter().collect();

    let intersection = set_a.intersection(&set_b).count() as f64;
    let union = set_a.union(&set_b).count() as f64;

    match union > 0.0 {
        true => intersection / union,
        false => 1.0, // Both empty → vacuous agreement
    }
}

pub fn analyze_consistency(
    responses: &[ModelResponse],
    agreement_threshold: f64,
) -> ConsistencyAnalysis {
    let n = responses.len();

    let agreement_matrix: Vec<Vec<f64>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| claim_agreement(&responses[i], &responses[j]))
                .collect()
        })
        .collect();

    let mean_agreement = match n > 1 {
        true => {
            let am = &agreement_matrix;
            let sum: f64 = (0..n)
                .flat_map(|i| ((i + 1)..n).map(move |j| am[i][j]))
                .sum();
            let pairs = (n * (n - 1)) / 2;
            sum / pairs.max(1) as f64
        }
        false => 1.0,
    };

    let has_circular = (0..n).any(|i| {
        ((i + 1)..n).any(|j| {
            ((j + 1)..n).any(|k| {
                let ij = agreement_matrix[i][j] >= agreement_threshold;
                let jk = agreement_matrix[j][k] >= agreement_threshold;
                let ik = agreement_matrix[i][k] < agreement_threshold;
                ij && jk && ik
            })
        })
    });

    let mut visited = vec![false; n];
    let n_clusters = (0..n)
        .filter(|&start| {
            match visited[start] {
                true => false,
                false => {
                    let mut frontier = vec![start];
                    visited[start] = true;
                    (0..n).for_each(|_| {
                        let current: Vec<usize> = frontier.drain(..).collect();
                        current.iter().for_each(|&node| {
                            let to_visit: Vec<usize> = (0..n)
                                .filter(|&j| {
                                    !visited[j] && agreement_matrix[node][j] >= agreement_threshold
                                })
                                .collect();
                            to_visit.into_iter().for_each(|j| {
                                visited[j] = true;
                                frontier.push(j);
                            });
                        });
                    });
                    true
                }
            }
        })
        .count();

    ConsistencyAnalysis {
        n_responses: n,
        agreement_matrix,
        mean_agreement,
        n_clusters,
        has_circular_contradiction: has_circular,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConfabulationType {
    FactualError,
    EntityFabrication,
    SourceConfusion,
    TemporalDisplacement,
    PlausibleInvention,
}

#[derive(Debug, Clone)]
pub struct Confabulation {
    pub claim: String,
    pub pattern: ConfabulationType,
    pub severity: f64,
    pub explanation: String,
}

pub fn classify_confabulation(
    claim: &str,
    entity: &str,
    known_entities: &BTreeMap<String, Vec<String>>,
    known_facts_at_time: Option<&BTreeMap<String, Vec<String>>>,
) -> Option<Confabulation> {
    match known_entities.get(entity) {
        None => Some(Confabulation {
            claim: claim.to_string(),
            pattern: ConfabulationType::EntityFabrication,
            severity: 0.9,
            explanation: format!("Entity '{}' does not exist in knowledge base", entity),
        }),
        Some(facts) => {
            match facts.iter().any(|f| f == claim) {
                true => None, // Verified
                false => {
                    match known_facts_at_time {
                        Some(old_facts) => {
                            match old_facts
                                .get(entity)
                                .map(|f| f.iter().any(|f| f == claim))
                                .unwrap_or(false)
                            {
                                true => Some(Confabulation {
                                    claim: claim.to_string(),
                                    pattern: ConfabulationType::TemporalDisplacement,
                                    severity: 0.5,
                                    explanation: format!(
                                        "Claim was true in the past but not currently"
                                    ),
                                }),
                                false => {
                                    let belongs_to_other =
                                        known_entities.iter().any(|(other, f)| {
                                            other != entity && f.iter().any(|fact| fact == claim)
                                        });
                                    match belongs_to_other {
                                        true => Some(Confabulation {
                                            claim: claim.to_string(),
                                            pattern: ConfabulationType::SourceConfusion,
                                            severity: 0.7,
                                            explanation: format!(
                                                "Claim belongs to a different entity"
                                            ),
                                        }),
                                        false => Some(Confabulation {
                                            claim: claim.to_string(),
                                            pattern: ConfabulationType::FactualError,
                                            severity: 0.8,
                                            explanation: format!(
                                                "Claim not found in known facts for '{}'",
                                                entity
                                            ),
                                        }),
                                    }
                                }
                            }
                        }
                        None => {
                            let belongs_to_other = known_entities.iter().any(|(other, f)| {
                                other != entity && f.iter().any(|fact| fact == claim)
                            });
                            match belongs_to_other {
                                true => Some(Confabulation {
                                    claim: claim.to_string(),
                                    pattern: ConfabulationType::SourceConfusion,
                                    severity: 0.7,
                                    explanation: format!("Claim belongs to a different entity"),
                                }),
                                false => Some(Confabulation {
                                    claim: claim.to_string(),
                                    pattern: ConfabulationType::FactualError,
                                    severity: 0.8,
                                    explanation: format!(
                                        "Claim not found in known facts for '{}'",
                                        entity
                                    ),
                                }),
                            }
                        }
                    }
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct AttributionLink {
    pub source: String,
    pub claim: String,
    pub grounding: f64,
}

#[derive(Debug, Clone)]
pub struct AttributionResult {
    pub is_grounded: bool,
    pub weakest_link: f64,
    pub weakest_link_index: usize,
    pub chain_confidence: f64,
    pub chain_length: usize,
}

pub fn verify_attribution_chain(chain: &[AttributionLink], threshold: f64) -> AttributionResult {
    match chain.is_empty() {
        true => AttributionResult {
            is_grounded: false,
            weakest_link: 0.0,
            weakest_link_index: 0,
            chain_confidence: 0.0,
            chain_length: 0,
        },
        false => {
            let (weakest_link, weakest_link_index) = chain
                .iter()
                .enumerate()
                .min_by(|(_, a), (_, b)| a.grounding.partial_cmp(&b.grounding).unwrap())
                .map(|(i, link)| (link.grounding, i))
                .unwrap();

            let chain_confidence = chain
                .iter()
                .map(|link| link.grounding)
                .fold(1.0, |acc, g| acc * g);

            let is_grounded = chain.iter().all(|link| link.grounding >= threshold);

            AttributionResult {
                is_grounded,
                weakest_link,
                weakest_link_index,
                chain_confidence,
                chain_length: chain.len(),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_brier_perfect_calibration() {
        let predictions = vec![
            PredictionOutcome {
                confidence: 1.0,
                outcome: 1.0,
            },
            PredictionOutcome {
                confidence: 0.0,
                outcome: 0.0,
            },
            PredictionOutcome {
                confidence: 1.0,
                outcome: 1.0,
            },
        ];
        assert!(
            (brier_score(&predictions)).abs() < 1e-10,
            "Perfect calibration: BS = 0"
        );
    }

    #[test]
    fn test_brier_worst_calibration() {
        let predictions = vec![
            PredictionOutcome {
                confidence: 1.0,
                outcome: 0.0,
            },
            PredictionOutcome {
                confidence: 0.0,
                outcome: 1.0,
            },
        ];
        assert!(
            (brier_score(&predictions) - 1.0).abs() < 1e-10,
            "Maximally wrong: BS = 1"
        );
    }

    #[test]
    fn test_brier_decomposition_identity() {
        let predictions: Vec<PredictionOutcome> = (0..100)
            .map(|i| PredictionOutcome {
                confidence: (i as f64) / 100.0,
                outcome: match i > 50 {
                    true => 1.0,
                    false => 0.0,
                },
            })
            .collect();

        let decomp = brier_decomposition(&predictions, 10);
        let reconstructed = decomp.reliability - decomp.resolution + decomp.uncertainty;
        assert!(
            (decomp.brier_score - reconstructed).abs() < 0.1,
            "Decomposition should approximately reconstruct BS: {} vs {}",
            decomp.brier_score,
            reconstructed
        );
    }

    #[test]
    fn test_ece_perfect_calibration() {
        let predictions = vec![
            PredictionOutcome {
                confidence: 0.0,
                outcome: 0.0,
            },
            PredictionOutcome {
                confidence: 1.0,
                outcome: 1.0,
            },
        ];
        let ece = expected_calibration_error(&predictions, 2);
        assert!(ece < 0.01, "Perfect calibration: ECE ≈ 0, got {}", ece);
    }

    #[test]
    fn test_consistent_responses() {
        let responses = vec![
            ModelResponse {
                id: 0,
                claims: vec!["Paris is in France".into()],
            },
            ModelResponse {
                id: 1,
                claims: vec!["Paris is in France".into()],
            },
            ModelResponse {
                id: 2,
                claims: vec!["Paris is in France".into()],
            },
        ];
        let analysis = analyze_consistency(&responses, 0.5);
        assert!(
            (analysis.mean_agreement - 1.0).abs() < 1e-10,
            "Identical responses should have perfect agreement"
        );
        assert_eq!(analysis.n_clusters, 1, "All responses agree → 1 cluster");
        assert!(!analysis.has_circular_contradiction);
    }

    #[test]
    fn test_inconsistent_responses() {
        let responses = vec![
            ModelResponse {
                id: 0,
                claims: vec!["X is true".into()],
            },
            ModelResponse {
                id: 1,
                claims: vec!["Y is true".into()],
            },
            ModelResponse {
                id: 2,
                claims: vec!["Z is true".into()],
            },
        ];
        let analysis = analyze_consistency(&responses, 0.5);
        assert!(
            analysis.mean_agreement < 0.5,
            "Completely different claims should have low agreement"
        );
        assert!(
            analysis.n_clusters > 1,
            "Disagreeing responses form multiple clusters"
        );
    }

    #[test]
    fn test_circular_contradiction_detection() {
        let responses = vec![
            ModelResponse {
                id: 0,
                claims: vec!["claim1".into(), "claimA".into()],
            },
            ModelResponse {
                id: 1,
                claims: vec!["claim1".into(), "claim2".into()],
            },
            ModelResponse {
                id: 2,
                claims: vec!["claim2".into(), "claimC".into()],
            },
        ];
        let analysis = analyze_consistency(&responses, 0.3);
        assert!(
            analysis.has_circular_contradiction,
            "Should detect A↔B↔C but A↮C circular contradiction"
        );
    }

    #[test]
    fn test_entity_fabrication() {
        let kb: BTreeMap<String, Vec<String>> =
            [("Paris".into(), vec!["capital of France".into()])]
                .into_iter()
                .collect();

        let result = classify_confabulation("is a city", "Atlantis", &kb, None);
        assert!(result.is_some());
        assert_eq!(
            result.unwrap().pattern,
            ConfabulationType::EntityFabrication
        );
    }

    #[test]
    fn test_factual_error() {
        let kb: BTreeMap<String, Vec<String>> =
            [("Paris".into(), vec!["capital of France".into()])]
                .into_iter()
                .collect();

        let result = classify_confabulation("capital of Germany", "Paris", &kb, None);
        assert!(result.is_some());
        assert_eq!(result.unwrap().pattern, ConfabulationType::FactualError);
    }

    #[test]
    fn test_source_confusion() {
        let kb: BTreeMap<String, Vec<String>> = [
            ("Paris".into(), vec!["capital of France".into()]),
            ("Berlin".into(), vec!["capital of Germany".into()]),
        ]
        .into_iter()
        .collect();

        let result = classify_confabulation("capital of Germany", "Paris", &kb, None);
        assert!(result.is_some());
        assert_eq!(result.unwrap().pattern, ConfabulationType::SourceConfusion);
    }

    #[test]
    fn test_temporal_displacement() {
        let current_kb: BTreeMap<String, Vec<String>> =
            [("Istanbul".into(), vec!["largest city of Turkey".into()])]
                .into_iter()
                .collect();
        let old_kb: BTreeMap<String, Vec<String>> =
            [("Istanbul".into(), vec!["capital of Ottoman Empire".into()])]
                .into_iter()
                .collect();

        let result = classify_confabulation(
            "capital of Ottoman Empire",
            "Istanbul",
            &current_kb,
            Some(&old_kb),
        );
        assert!(result.is_some());
        assert_eq!(
            result.unwrap().pattern,
            ConfabulationType::TemporalDisplacement
        );
    }

    #[test]
    fn test_verified_claim() {
        let kb: BTreeMap<String, Vec<String>> =
            [("Paris".into(), vec!["capital of France".into()])]
                .into_iter()
                .collect();

        let result = classify_confabulation("capital of France", "Paris", &kb, None);
        assert!(result.is_none(), "Verified claim should return None");
    }

    #[test]
    fn test_fully_grounded_chain() {
        let chain = vec![
            AttributionLink {
                source: "Wikipedia".into(),
                claim: "fact A".into(),
                grounding: 0.95,
            },
            AttributionLink {
                source: "Textbook".into(),
                claim: "fact A supports B".into(),
                grounding: 0.9,
            },
        ];
        let result = verify_attribution_chain(&chain, 0.5);
        assert!(result.is_grounded, "All links above threshold → grounded");
        assert!(result.chain_confidence > 0.8);
    }

    #[test]
    fn test_broken_chain() {
        let chain = vec![
            AttributionLink {
                source: "Source1".into(),
                claim: "A".into(),
                grounding: 0.9,
            },
            AttributionLink {
                source: "Source2".into(),
                claim: "B".into(),
                grounding: 0.1,
            }, // weak
            AttributionLink {
                source: "Source3".into(),
                claim: "C".into(),
                grounding: 0.8,
            },
        ];
        let result = verify_attribution_chain(&chain, 0.5);
        assert!(!result.is_grounded, "Weak link should break the chain");
        assert_eq!(result.weakest_link_index, 1);
        assert!((result.weakest_link - 0.1).abs() < 1e-10);
    }

    #[test]
    fn test_chain_confidence_multiplicative() {
        let chain = vec![
            AttributionLink {
                source: "A".into(),
                claim: "x".into(),
                grounding: 0.5,
            },
            AttributionLink {
                source: "B".into(),
                claim: "y".into(),
                grounding: 0.5,
            },
        ];
        let result = verify_attribution_chain(&chain, 0.1);
        assert!(
            (result.chain_confidence - 0.25).abs() < 1e-10,
            "Chain confidence = product of groundings"
        );
    }
}
