// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_3__hallucination_detection.rs bytes=30662 sha256=8dd6c7248d855c33c5a803a60318b7c115106f16c4a7b07b8804d029d43159c8
//! # L034_3 — Hallucination Detection
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Epistemic Calibration & Presheaf Consistency
//! substrate: Rust
//!
//! # Problem 9: Brier Score as Calibration Morphism
//! Define the Brier score BS = (1/N) Σ (p_i - o_i)² as a morphism from
//! the space of (confidence, outcome) pairs to [0,1]. A perfectly calibrated
//! model has BS = 0. Decompose into reliability + resolution - uncertainty.
//!
//! # Problem 10: Self-Consistency Graph
//! Given K responses to the same prompt, build a consistency graph where
//! nodes are responses and edges are weighted by pairwise agreement.
//! The chromatic number of the disagreement graph measures the minimum
//! number of contradictory "opinion clusters". H¹ of this graph detects
//! circular contradictions.
//!
//! # Problem 11: Confabulation Pattern Classifier
//! Classify hallucination types as morphisms in an error category:
//!   - Factual error: referent exists but claim is false
//!   - Entity fabrication: referent does not exist
//!   - Source confusion: attributes from source A applied to entity B
//!   - Temporal displacement: fact was true at time t₁ but not t₂
//!
//! # Problem 12: Attribution Chain Verifier
//! Model the chain of evidence as a composable sequence of morphisms:
//!   claim → source₁ → source₂ → ... → ground truth.
//! If any morphism in the chain is ungrounded (grounding < threshold),
//! the chain breaks and the claim is flagged as potentially hallucinated.
//!
//! Tower bridges:
//!   down → L034 (semantic fiber bundles: section tears, grounding scores)
//!   down → L034_1 (comp-ling: perplexity as surprise measure)
//!   up   → L034_4 (formal grammar: structural consistency of claims)

use std::collections::BTreeMap;

// ═══════════════════════════════════════════════════════════════════
// Problem 9: Brier Score & Calibration
// ═══════════════════════════════════════════════════════════════════

/// A prediction-outcome pair for calibration analysis.
#[derive(Debug, Clone, Copy)]
pub struct PredictionOutcome {
    /// Model's predicted probability (confidence) in [0, 1].
    pub confidence: f64,
    /// Actual outcome: 1.0 = true, 0.0 = false.
    pub outcome: f64,
}

/// Brier score decomposition.
#[derive(Debug, Clone)]
pub struct BrierDecomposition {
    /// Total Brier score: (1/N) Σ (p_i - o_i)².
    pub brier_score: f64,
    /// Reliability: measures how far bin means deviate from bin frequencies.
    pub reliability: f64,
    /// Resolution: measures how far bin frequencies deviate from overall base rate.
    pub resolution: f64,
    /// Uncertainty: base rate × (1 - base rate). Irreducible.
    pub uncertainty: f64,
    /// Number of calibration bins used.
    pub n_bins: usize,
}

/// Compute the Brier score: BS = (1/N) Σ (p_i - o_i)².
///
/// BS ∈ [0, 1]. Lower is better.
/// BS = 0 for perfect calibration; BS = 1 for maximally wrong.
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

/// Decompose the Brier score into reliability, resolution, and uncertainty.
///
/// Uses binning: group predictions into `n_bins` bins by confidence level.
/// BS = Reliability - Resolution + Uncertainty
///
/// - Reliability: Σ (n_k / N) (mean_conf_k - freq_k)²  (lower = better calibrated)
/// - Resolution: Σ (n_k / N) (freq_k - base_rate)²      (higher = more informative)
/// - Uncertainty: base_rate × (1 - base_rate)             (fixed by the data)
pub fn brier_decomposition(predictions: &[PredictionOutcome], n_bins: usize) -> BrierDecomposition {
    let n = predictions.len().max(1) as f64;
    let base_rate: f64 = predictions.iter().map(|po| po.outcome).sum::<f64>() / n;
    let uncertainty = base_rate * (1.0 - base_rate);

    // Bin predictions by confidence level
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

/// Expected Calibration Error: ECE = Σ (n_k / N) |acc_k - conf_k|.
///
/// An alternative to the Brier score that focuses purely on calibration.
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

// ═══════════════════════════════════════════════════════════════════
// Problem 10: Self-Consistency Graph
// ═══════════════════════════════════════════════════════════════════

/// A response from the model to a prompt.
#[derive(Debug, Clone)]
pub struct ModelResponse {
    /// Response identifier.
    pub id: usize,
    /// Key factual claims extracted from the response.
    pub claims: Vec<String>,
}

/// Self-consistency analysis result.
#[derive(Debug, Clone)]
pub struct ConsistencyAnalysis {
    /// Number of responses analyzed.
    pub n_responses: usize,
    /// Pairwise agreement matrix (symmetric, [0,1]).
    pub agreement_matrix: Vec<Vec<f64>>,
    /// Mean pairwise agreement.
    pub mean_agreement: f64,
    /// Number of strongly connected components (opinion clusters).
    pub n_clusters: usize,
    /// Whether any circular contradictions exist (A agrees with B,
    /// B agrees with C, but A contradicts C).
    pub has_circular_contradiction: bool,
}

/// Compute pairwise claim agreement (Jaccard similarity of claim sets).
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

/// Analyze self-consistency of K model responses.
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

    // Detect circular contradictions: i agrees with j, j agrees with k, but i disagrees with k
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

    // Count clusters via simple connected-components on the agreement graph
    let mut visited = vec![false; n];
    let n_clusters = (0..n)
        .filter(|&start| {
            match visited[start] {
                true => false,
                false => {
                    // BFS from this node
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

// ═══════════════════════════════════════════════════════════════════
// Problem 11: Confabulation Pattern Classifier
// ═══════════════════════════════════════════════════════════════════

/// Type of confabulation (hallucination pattern).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConfabulationType {
    /// Claim about a real entity is factually incorrect.
    FactualError,
    /// Claim refers to an entity that does not exist.
    EntityFabrication,
    /// Attributes from one source incorrectly applied to another entity.
    SourceConfusion,
    /// Fact was true at one time but not at the stated time.
    TemporalDisplacement,
    /// Plausible-sounding but entirely invented claim.
    PlausibleInvention,
}

/// A detected confabulation with classification and severity.
#[derive(Debug, Clone)]
pub struct Confabulation {
    /// The confabulated claim text.
    pub claim: String,
    /// Classification of the confabulation type.
    pub pattern: ConfabulationType,
    /// Severity score in [0, 1]. Higher = more severe.
    pub severity: f64,
    /// Explanation of why this is a confabulation.
    pub explanation: String,
}

/// Classify a claim against known facts.
///
/// Ground truth is provided as a map: entity → set of known true claims.
/// Returns None if the claim is verified, Some(Confabulation) if not.
pub fn classify_confabulation(
    claim: &str,
    entity: &str,
    known_entities: &BTreeMap<String, Vec<String>>,
    known_facts_at_time: Option<&BTreeMap<String, Vec<String>>>,
) -> Option<Confabulation> {
    // Check if entity exists
    match known_entities.get(entity) {
        None => Some(Confabulation {
            claim: claim.to_string(),
            pattern: ConfabulationType::EntityFabrication,
            severity: 0.9,
            explanation: format!("Entity '{}' does not exist in knowledge base", entity),
        }),
        Some(facts) => {
            // Entity exists — check if claim matches known facts
            match facts.iter().any(|f| f == claim) {
                true => None, // Verified
                false => {
                    // Check for temporal displacement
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
                                    // Check for source confusion: does this fact belong to another entity?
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

// ═══════════════════════════════════════════════════════════════════
// Problem 12: Attribution Chain Verifier
// ═══════════════════════════════════════════════════════════════════

/// A link in an attribution chain: source → claim with a grounding score.
#[derive(Debug, Clone)]
pub struct AttributionLink {
    /// The source providing evidence.
    pub source: String,
    /// The claim being supported.
    pub claim: String,
    /// Grounding score: how well the source supports the claim. [0, 1].
    pub grounding: f64,
}

/// Attribution chain verification result.
#[derive(Debug, Clone)]
pub struct AttributionResult {
    /// Whether the full chain is grounded (all links above threshold).
    pub is_grounded: bool,
    /// The weakest link's grounding score.
    pub weakest_link: f64,
    /// Index of the weakest link.
    pub weakest_link_index: usize,
    /// Overall chain confidence: product of all link groundings.
    pub chain_confidence: f64,
    /// Number of links in the chain.
    pub chain_length: usize,
}

/// Verify an attribution chain.
///
/// The chain is a composable sequence of morphisms:
///   claim → source₁ → source₂ → ... → ground truth.
///
/// The chain is grounded iff every link has grounding ≥ threshold.
/// Chain confidence = Π grounding_i (product over all links).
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

    // ═══ Problem 9: Brier Score ═══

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
        // BS = Reliability - Resolution + Uncertainty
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
        // Should approximately equal the Brier score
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

    // ═══ Problem 10: Self-Consistency ═══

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
        // A agrees with B (share claim 1), B agrees with C (share claim 2),
        // but A disagrees with C (no shared claims)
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
        // A-B share "claim1" (Jaccard ≥ 0.33), B-C share "claim2" (Jaccard ≥ 0.33),
        // A-C share nothing (Jaccard = 0) → circular contradiction
        assert!(
            analysis.has_circular_contradiction,
            "Should detect A↔B↔C but A↮C circular contradiction"
        );
    }

    // ═══ Problem 11: Confabulation Classification ═══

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

        // Claiming "capital of Germany" about Paris when that fact belongs to Berlin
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

    // ═══ Problem 12: Attribution Chain ═══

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_3__hallucination_detection.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hallucination_detection.rs bytes=22193 sha256=c20e3f74f8fc6b7cd4e452a23ade659395572f1f0daaf048dd35e979ee137ab0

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__hallucination_detection.rs
