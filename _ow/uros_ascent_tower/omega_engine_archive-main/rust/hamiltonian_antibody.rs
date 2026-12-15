// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__hamiltonian_antibody.rs bytes=38982 sha256=b9bf86b2a1820aa686ddc99ec083ecc5c89c10737c3eb6aa2f2f4fcf490589a6
//! --- yaml
//! title: hamiltonian_antibody
//! file_name: hamiltonian_antibody.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/hamiltonian_antibody.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent.lambdas.l108.hamiltonian_antibody
//! content_hash: 35f065efeee91f0bfb5cb68b5d2dc54aefdc86a5f5286ab0e28bb8c4f86d4b4f
//! version: 2
//! ---
//! # Hamiltonian Antibody Engine
//!
//! Reactive antibody generation that fires **inside** Hamiltonian mutations.
//!
//! When the EpistemicSieve or Master detects a sign-problem (via trap alerts,
//! cohomological obstruction, or Superposition verdict), this engine inspects
//! the **geometric failure mode** and synthesizes a targeted constraint that
//! blocks that specific topological pathology in the next generation.
//!
//! The key difference from `AntiMorphismConstraint::synthesize()` in `trace.rs`:
//! - `trace.rs` operates on **trap signatures** (aggregated failure patterns)
//! - This engine operates on **geometric structure** (H1 cycles, parity, lattice)
//!
//! ## Antibody Types
//!
//! 1. **CycleFrustrationAntibody**: When a specific cycle in the lattice graph
//!    carries odd parity (Z2 obstruction), block mutations that assume that
//!    cycle is gauge-removable.
//!
//! 2. **ParityViolationAntibody**: When parity composition across a path
//!    violates expected fermion statistics, inject a constraint requiring
//!    explicit anticommutation checks.
//!
//! 3. **SpectralGapAntibody**: When the magic gap (stabilizer entropy)
//!    exceeds a threshold, block perturbative approaches and force
//!    non-perturbative machinery.
//!
//! 4. **BasisRotationAntibody**: When the sign problem persists across
//!    multiple basis choices, synthesize a constraint that forces the
//!    next generation to try a geometrically orthogonal basis family.

use serde::{Deserialize, Serialize};

use crate::omega_engine::omega_engine_immune::{AntiMorphism, EscapeStrategy};
use crate::omega_engine::omega_engine_sieve::TrapDetector;
use crate::omega_engine::omega_engine_trace::AntiMorphismConstraint;
use crate::omega_engine::CohomologicalObstruction;

// ---------------------------------------------------------------------------
// 1. GeometricFailureMode — what went wrong geometrically
// ---------------------------------------------------------------------------

/// A classified geometric failure mode from Hamiltonian analysis.
///
/// These are NOT trap patterns (string-level). They are structural
/// properties of the lattice/Hamiltonian that caused the sign problem.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum GeometricFailureMode {
    /// A specific cycle in the lattice graph carries frustrated (odd) parity.
    /// Fields: cycle edge indices, H1 dimension contribution
    FrustratedCycle {
        /// Edge indices forming the frustrated cycle
        cycle_edges: Vec<usize>,
        /// Number of odd-parity edges in this cycle
        odd_edge_count: usize,
        /// Total cycle length
        cycle_length: usize,
    },

    /// Parity composition along a hopping path violates expected statistics.
    /// The fermion sign accumulated along a path disagrees with the
    /// winding number parity.
    ParityPathViolation {
        /// The path (vertex sequence)
        path: Vec<usize>,
        /// Expected parity from winding
        expected_parity_odd: bool,
        /// Actual parity from hopping signs
        actual_parity_odd: bool,
    },

    /// The stabilizer entropy (magic gap) is too large for perturbative methods.
    /// M_gap > threshold indicates the sign problem has deep topological protection.
    LargeStabilizerEntropy {
        /// The magic gap value
        m_gap: f64,
        /// H1 dimension (number of independent frustrated cycles)
        h1_dim: usize,
        /// Threshold that was exceeded
        threshold: f64,
    },

    /// Sign problem persists across multiple basis rotations.
    /// The obstruction is basis-independent (genuine topological invariant).
    BasisIndependentObstruction {
        /// Number of basis rotations attempted
        bases_tried: usize,
        /// H1 dimension (invariant across all bases)
        h1_dim: usize,
        /// Minimum sign severity across all bases
        min_sign_severity: f64,
    },

    /// Non-bipartite lattice geometry makes stoquastic transformation impossible.
    NonBipartiteLattice {
        /// Smallest odd cycle length found
        smallest_odd_cycle: usize,
        /// Total number of odd cycles
        odd_cycle_count: usize,
    },
}

// ---------------------------------------------------------------------------
// 2. HamiltonianAntibody — the synthesized constraint
// ---------------------------------------------------------------------------

/// A constraint synthesized from geometric analysis of a Hamiltonian.
///
/// This is more targeted than generic `AntiMorphismConstraint` because
/// it carries the actual geometric evidence (cycle indices, parity paths)
/// that caused the sign problem.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HamiltonianAntibody {
    /// Unique identifier
    pub id: String,
    /// The geometric failure mode this antibody targets
    pub failure_mode: GeometricFailureMode,
    /// The anti-morphism constraint to inject into the next generation
    pub constraint: AntiMorphismConstraint,
    /// The system-wide anti-morphism to register in the forge
    pub anti_morphism: AntiMorphism,
    /// Severity [0.0, 1.0] — how strongly this should constrain evolution
    pub severity: f64,
}

// ---------------------------------------------------------------------------
// 2b. AblationBlueprint — structural constraint injection
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct AblationBlueprint {
    pub target_nodes: Vec<String>,
    pub ablation_reason: String,
    pub stable_norm: f64,
}

// ---------------------------------------------------------------------------
// 3. HamiltonianAntibodyEngine — the synthesis engine
// ---------------------------------------------------------------------------

/// Engine that inspects geometric failure modes and synthesizes targeted antibodies.
///
/// Usage:
/// ```text
/// // In forge.observe_outcome(), after sign detection:
/// let failures = HamiltonianAntibodyEngine::diagnose(&outcome, &bridge);
/// for failure in &failures {
///     let antibody = HamiltonianAntibodyEngine::synthesize(morphism_id, failure);
///     forge.register_anti_morphism(antibody.anti_morphism);
///     child.active_antibodies.push(antibody.constraint);
/// }
/// ```
pub struct HamiltonianAntibodyEngine;

impl HamiltonianAntibodyEngine {
    /// Diagnose geometric failure modes from outcome alerts and optional bridge data.
    ///
    /// Inspects trap alerts for FSP-specific patterns and classifies the
    /// underlying geometric cause.
    pub fn diagnose_from_alerts(
        alerts: &[crate::omega_engine::omega_engine_sieve::TrapAlert],
        h1_dim: Option<usize>,
        frustrated_cycles: Option<&[Vec<usize>]>,
    ) -> Vec<GeometricFailureMode> {
        alerts
            .iter()
            .flat_map(|alert| -> Vec<GeometricFailureMode> {
                match alert.detector {
                    TrapDetector::FixedNodeApproximation
                    | TrapDetector::ConstrainedPathMonteCarlo => {
                        // These traps indicate the morphism tried to approximate
                        // around a frustrated cycle. If we have cycle data, identify it.
                        if let Some(cycles) = frustrated_cycles {
                            cycles
                                .iter()
                                .map(|cycle| {
                                    // Each cycle from the H1 basis is frustrated
                                    GeometricFailureMode::FrustratedCycle {
                                        cycle_edges: cycle.clone(),
                                        odd_edge_count: 1, // At least one odd edge per frustrated cycle
                                        cycle_length: cycle.len(),
                                    }
                                })
                                .collect()
                        } else if let Some(dim) = h1_dim {
                            if dim > 0 {
                                // No specific cycle data, but H1 > 0 means frustration exists
                                vec![GeometricFailureMode::LargeStabilizerEntropy {
                                    m_gap: alert.severity,
                                    h1_dim: dim,
                                    threshold: 0.5,
                                }]
                            } else {
                                vec![]
                            }
                        } else {
                            vec![]
                        }
                    }
                    TrapDetector::ClassicalSignAnsatz
                    | TrapDetector::TopologicalBerryPhaseOmission => {
                        // These traps indicate the morphism ignored the topological
                        // protection of the sign problem. Likely basis-independent.
                        vec![GeometricFailureMode::BasisIndependentObstruction {
                            bases_tried: 1,
                            h1_dim: h1_dim.unwrap_or(1),
                            min_sign_severity: alert.severity,
                        }]
                    }
                    TrapDetector::SignSmoothingRegression | TrapDetector::CanonicalMCRegression => {
                        // Smoothing/averaging traps -> non-bipartite lattice
                        frustrated_cycles
                            .map(|cycles| {
                                let odd_count = cycles.len();
                                let smallest = cycles.iter().map(|c| c.len()).min().unwrap_or(3);
                                GeometricFailureMode::NonBipartiteLattice {
                                    smallest_odd_cycle: smallest,
                                    odd_cycle_count: odd_count,
                                }
                            })
                            .into_iter()
                            .collect()
                    }
                    TrapDetector::QuantumInterferenceErased => {
                        // Fatal: quantum interference destroyed -> large stabilizer entropy
                        vec![GeometricFailureMode::LargeStabilizerEntropy {
                            m_gap: 1.0, // Maximum severity
                            h1_dim: h1_dim.unwrap_or(1),
                            threshold: 0.3,
                        }]
                    }
                    _ => vec![], // Non-FSP traps handled by generic AntiMorphismConstraint
                }
            })
            .collect()
    }

    /// Synthesize a targeted antibody from a classified geometric failure mode.
    ///
    /// The antibody carries:
    /// 1. An `AntiMorphismConstraint` for the child morphism's `active_antibodies`
    /// 2. An `AntiMorphism` for the forge's system-wide immune registry
    pub fn synthesize(
        morphism_id: &str,
        failure: &GeometricFailureMode,
        antibody_counter: &mut u32,
    ) -> HamiltonianAntibody {
        *antibody_counter += 1;
        let id = format!("ham-ab-{}-{}", morphism_id, antibody_counter);

        match failure {
            GeometricFailureMode::FrustratedCycle {
                cycle_edges,
                odd_edge_count,
                cycle_length,
            } => {
                let severity = (*odd_edge_count as f64 / *cycle_length as f64).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![TrapDetector::FixedNodeApproximation],
                    format!("frustrated-cycle-len{}", cycle_length),
                    EscapeStrategy::FormalismShift,
                    0.0,
                );
                anti_morphism.forbid("gauge transform");
                anti_morphism.forbid("basis rotation removes sign");
                anti_morphism.forbid(&format!("cycle length {} is even", cycle_length));
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::FixedNodeApproximation,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 50.0 * severity,
                        detector_profile: vec![TrapDetector::FixedNodeApproximation],
                        evidence_samples: vec![format!(
                            "Frustrated cycle: {} edges, {} odd",
                            cycle_edges.len(),
                            odd_edge_count
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonTrivialHolonomy,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::FixedNodeApproximation,
                        TrapDetector::ClassicalSignAnsatz,
                    ],
                    mandatory_outputs: vec![
                        "FrustratedCycleAcknowledgement".into(),
                        "NonPerturbativeApproach".into(),
                    ],
                    minimum_resource_burn: Some(crate::omega_engine::AffineResourceCost {
                        computation_cycles: 5,
                        cohomological_complexity: 3,
                        standard_derivations_burned: 2,
                    }),
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::ParityPathViolation {
                path,
                expected_parity_odd,
                actual_parity_odd,
            } => {
                let severity = 0.8;

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![TrapDetector::ClassicalSignAnsatz],
                    format!("parity-violation-path-len{}", path.len()),
                    EscapeStrategy::DimensionalGrounding,
                    0.0,
                );
                anti_morphism.forbid("ignore fermion statistics");
                anti_morphism.forbid("classical parity");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::ClassicalSignAnsatz,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 40.0,
                        detector_profile: vec![TrapDetector::ClassicalSignAnsatz],
                        evidence_samples: vec![format!(
                            "Parity violation: path len {}, expected odd={}, actual odd={}",
                            path.len(),
                            expected_parity_odd,
                            actual_parity_odd
                        )],
                    },
                    forbidden_topology: vec![CohomologicalObstruction::SignSmoothingForbidden],
                    enforced_invariants: vec![],
                    round_protocol_override: None,
                    additional_detectors: vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                    ],
                    mandatory_outputs: vec![
                        "ExplicitParityTracking".into(),
                        "AnticommutationVerification".into(),
                    ],
                    minimum_resource_burn: None,
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::LargeStabilizerEntropy {
                m_gap,
                h1_dim,
                threshold,
            } => {
                let severity = (*m_gap / threshold.max(0.01)).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::QuantumInterferenceErased,
                        TrapDetector::ExactDiagSaturationRegression,
                    ],
                    format!("stabilizer-entropy-h1={}-mgap={:.2}", h1_dim, m_gap),
                    EscapeStrategy::OrthonormalRotation {
                        orthogonal_vector: vec![],
                    },
                    0.0,
                );
                anti_morphism.forbid("perturbative expansion");
                anti_morphism.forbid("small coupling");
                anti_morphism.forbid("mean field");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::QuantumInterferenceErased,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 100.0 * severity,
                        detector_profile: vec![
                            TrapDetector::QuantumInterferenceErased,
                            TrapDetector::ExactDiagSaturationRegression,
                        ],
                        evidence_samples: vec![format!(
                            "Large stabilizer entropy: M_gap={:.3}, H1 dim={}, threshold={}",
                            m_gap, h1_dim, threshold
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonPerturbativeVacuum,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::QuantumInterferenceErased,
                        TrapDetector::SignSmoothingRegression,
                    ],
                    mandatory_outputs: vec![
                        "NonPerturbativeMethodJustification".into(),
                        "StabilizerEntropyAcknowledgement".into(),
                        "SignCoherenceProof".into(),
                    ],
                    minimum_resource_burn: Some(crate::omega_engine::AffineResourceCost {
                        computation_cycles: 15,
                        cohomological_complexity: 5,
                        standard_derivations_burned: 3,
                    }),
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::BasisIndependentObstruction {
                bases_tried,
                h1_dim,
                min_sign_severity,
            } => {
                let severity = *min_sign_severity;

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                    ],
                    format!("basis-independent-h1={}-bases={}", h1_dim, bases_tried),
                    EscapeStrategy::OrthonormalRotation {
                        orthogonal_vector: vec![],
                    },
                    0.0,
                );
                anti_morphism.forbid("basis rotation solves sign");
                anti_morphism.forbid("single-particle basis");
                anti_morphism.forbid("unitary transform removes sign");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::TopologicalBerryPhaseOmission,
                        frequency: 1.0,
                        average_round_of_failure: 2.0,
                        lineage_span: *bases_tried,
                        cost_burden: 80.0 * severity,
                        detector_profile: vec![
                            TrapDetector::ClassicalSignAnsatz,
                            TrapDetector::TopologicalBerryPhaseOmission,
                        ],
                        evidence_samples: vec![format!(
                            "Basis-independent obstruction: {} bases tried, H1={}, min severity={:.3}",
                            bases_tried, h1_dim, min_sign_severity
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonTrivialHolonomy,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                        TrapDetector::QuantumInterferenceErased,
                    ],
                    mandatory_outputs: vec![
                        "TopologicalObstructionProof".into(),
                        "BasisIndependenceVerification".into(),
                        "CohomologicalClassification".into(),
                    ],
                    minimum_resource_burn: Some(crate::omega_engine::AffineResourceCost {
                        computation_cycles: 10,
                        cohomological_complexity: 5,
                        standard_derivations_burned: 3,
                    }),
                    solution_shape_override: Some("ProofStructure".into()),
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::NonBipartiteLattice {
                smallest_odd_cycle,
                odd_cycle_count,
            } => {
                let severity = (1.0 - 1.0 / (*odd_cycle_count as f64 + 1.0)).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::SignSmoothingRegression,
                        TrapDetector::CanonicalMCRegression,
                    ],
                    format!(
                        "non-bipartite-odd{}-min{}",
                        odd_cycle_count, smallest_odd_cycle
                    ),
                    EscapeStrategy::AntiTextbookMode,
                    0.0,
                );
                anti_morphism.forbid("bipartite decomposition");
                anti_morphism.forbid("stoquastic transformation");
                anti_morphism.forbid("sign reweighting");
                anti_morphism.forbid("Marshall sign rule");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::SignSmoothingRegression,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 60.0,
                        detector_profile: vec![
                            TrapDetector::SignSmoothingRegression,
                            TrapDetector::CanonicalMCRegression,
                        ],
                        evidence_samples: vec![format!(
                            "Non-bipartite lattice: {} odd cycles, smallest length {}",
                            odd_cycle_count, smallest_odd_cycle
                        )],
                    },
                    forbidden_topology: vec![CohomologicalObstruction::SignSmoothingForbidden],
                    enforced_invariants: vec![],
                    round_protocol_override: None,
                    additional_detectors: vec![
                        TrapDetector::SignSmoothingRegression,
                        TrapDetector::CanonicalMCRegression,
                        TrapDetector::FixedNodeApproximation,
                    ],
                    mandatory_outputs: vec![
                        "NonBipartiteAcknowledgement".into(),
                        "FrustrationGeometryAnalysis".into(),
                    ],
                    minimum_resource_burn: None,
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }
        }
    }

    /// Batch-synthesize antibodies from multiple detected failure modes.
    ///
    /// Deduplicates by failure mode type to avoid redundant constraints.
    pub fn synthesize_batch(
        morphism_id: &str,
        failures: &[GeometricFailureMode],
    ) -> Vec<HamiltonianAntibody> {
        let mut counter = 0u32;
        let mut seen_types = std::collections::HashSet::new();

        failures
            .iter()
            .filter_map(|failure| {
                let type_key = match failure {
                    GeometricFailureMode::FrustratedCycle { .. } => "frustrated_cycle",
                    GeometricFailureMode::ParityPathViolation { .. } => "parity_violation",
                    GeometricFailureMode::LargeStabilizerEntropy { .. } => "stabilizer_entropy",
                    GeometricFailureMode::BasisIndependentObstruction { .. } => "basis_independent",
                    GeometricFailureMode::NonBipartiteLattice { .. } => "non_bipartite",
                };

                seen_types
                    .insert(type_key.to_string())
                    .then(|| Self::synthesize(morphism_id, failure, &mut counter))
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sieve::TrapAlert;

    #[test]
    fn test_diagnose_fixed_node_with_cycles() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::FixedNodeApproximation,
            severity: 0.8,
            evidence: "fixed node".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let frustrated_cycles = vec![vec![0, 1, 2]]; // Triangle
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(1),
            Some(&frustrated_cycles),
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::FrustratedCycle {
                cycle_length: 3,
                ..
            }
        ));
    }

    #[test]
    fn test_diagnose_classical_sign_ansatz() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::ClassicalSignAnsatz,
            severity: 0.7,
            evidence: "classical sign".into(),
            historical_context: "".into(),
            round: 2,
            lambda_subgraph: None,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&alerts, Some(2), None);

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::BasisIndependentObstruction { h1_dim: 2, .. }
        ));
    }

    #[test]
    fn test_diagnose_quantum_interference_erased() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::QuantumInterferenceErased,
            severity: 0.9,
            evidence: "interference destroyed".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&alerts, Some(3), None);

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::LargeStabilizerEntropy { m_gap, h1_dim: 3, .. }
            if (*m_gap - 1.0).abs() < 1e-10
        ));
    }

    #[test]
    fn test_synthesize_frustrated_cycle_antibody() {
        let failure = GeometricFailureMode::FrustratedCycle {
            cycle_edges: vec![0, 1, 2],
            odd_edge_count: 1,
            cycle_length: 3,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-1", &failure, &mut counter);

        assert_eq!(antibody.id, "ham-ab-morph-1-1");
        assert!(!antibody.anti_morphism.forbidden_patterns.is_empty());
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"gauge transform".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"FrustratedCycleAcknowledgement".into()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"NonPerturbativeApproach".into()));
        assert!(!antibody.constraint.forbidden_topology.is_empty());
    }

    #[test]
    fn test_synthesize_large_stabilizer_entropy() {
        let failure = GeometricFailureMode::LargeStabilizerEntropy {
            m_gap: 0.8,
            h1_dim: 3,
            threshold: 0.5,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-2", &failure, &mut counter);

        assert!(antibody.severity > 1.0 - 1e-10); // 0.8 / 0.5 clamped to 1.0
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"perturbative expansion".to_string()));
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"mean field".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"NonPerturbativeMethodJustification".into()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"SignCoherenceProof".into()));
    }

    #[test]
    fn test_synthesize_non_bipartite() {
        let failure = GeometricFailureMode::NonBipartiteLattice {
            smallest_odd_cycle: 3,
            odd_cycle_count: 4,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-3", &failure, &mut counter);

        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"bipartite decomposition".to_string()));
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"Marshall sign rule".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"NonBipartiteAcknowledgement".into()));
    }

    #[test]
    fn test_synthesize_basis_independent() {
        let failure = GeometricFailureMode::BasisIndependentObstruction {
            bases_tried: 5,
            h1_dim: 2,
            min_sign_severity: 0.7,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-4", &failure, &mut counter);

        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"basis rotation solves sign".to_string()));
        assert_eq!(
            antibody.constraint.solution_shape_override,
            Some("ProofStructure".into())
        );
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"TopologicalObstructionProof".into()));
    }

    #[test]
    fn test_batch_deduplicates() {
        let failures = vec![
            GeometricFailureMode::FrustratedCycle {
                cycle_edges: vec![0, 1, 2],
                odd_edge_count: 1,
                cycle_length: 3,
            },
            GeometricFailureMode::FrustratedCycle {
                cycle_edges: vec![3, 4, 5],
                odd_edge_count: 1,
                cycle_length: 3,
            },
            GeometricFailureMode::LargeStabilizerEntropy {
                m_gap: 0.8,
                h1_dim: 2,
                threshold: 0.5,
            },
        ];

        let antibodies = HamiltonianAntibodyEngine::synthesize_batch("morph-5", &failures);
        // Should deduplicate the two FrustratedCycle failures
        assert_eq!(antibodies.len(), 2);
    }

    #[test]
    fn test_parity_violation_antibody() {
        let failure = GeometricFailureMode::ParityPathViolation {
            path: vec![0, 1, 2, 3],
            expected_parity_odd: true,
            actual_parity_odd: false,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-6", &failure, &mut counter);

        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"ignore fermion statistics".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"ExplicitParityTracking".into()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"AnticommutationVerification".into()));
    }

    #[test]
    fn test_diagnose_sign_smoothing_with_cycles() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::SignSmoothingRegression,
            severity: 0.6,
            evidence: "sign averaging".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let frustrated_cycles = vec![vec![0, 1, 2], vec![3, 4, 5, 6, 7]];
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(2),
            Some(&frustrated_cycles),
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::NonBipartiteLattice {
                smallest_odd_cycle: 3,
                odd_cycle_count: 2,
            }
        ));
    }

    #[test]
    fn test_empty_alerts_produce_no_failures() {
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&[], None, None);
        assert!(failures.is_empty());
    }

    #[test]
    fn test_non_fsp_alerts_produce_no_failures() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::TextbookRegression,
            severity: 0.5,
            evidence: "textbook".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&alerts, None, None);
        assert!(failures.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__hamiltonian_antibody.rs
// --- begin source: omega_engine_v0/hamiltonian_antibody.rs bytes=35400 sha256=a156043e0cf3acd82090acb855cf4cfcda305d9c55f7896158329a182ab19452
//! --- yaml
//! title: hamiltonian_antibody
//! file_name: hamiltonian_antibody.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/hamiltonian_antibody.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Hamiltonian Antibody Engine
//!
//! Reactive antibody generation that fires **inside** Hamiltonian mutations.
//!
//! When the EpistemicSieve or Curator detects a sign-problem (via trap alerts,
//! cohomological obstruction, or Superposition verdict), this engine inspects
//! the **geometric failure mode** and synthesizes a targeted constraint that
//! blocks that specific topological pathology in the next generation.
//!
//! The key difference from `AntiMorphismConstraint::synthesize()` in `trace.rs`:
//! - `trace.rs` operates on **trap signatures** (aggregated failure patterns)
//! - This engine operates on **geometric structure** (H¹ cycles, parity, lattice)
//!
//! ## Antibody Types
//!
//! 1. **CycleFrustrationAntibody**: When a specific cycle in the lattice graph
//!    carries odd parity (Z₂ obstruction), block mutations that assume that
//!    cycle is gauge-removable.
//!
//! 2. **ParityViolationAntibody**: When parity composition across a path
//!    violates expected fermion statistics, inject a constraint requiring
//!    explicit anticommutation checks.
//!
//! 3. **SpectralGapAntibody**: When the magic gap (stabilizer entropy)
//!    exceeds a threshold, block perturbative approaches and force
//!    non-perturbative machinery.
//!
//! 4. **BasisRotationAntibody**: When the sign problem persists across
//!    multiple basis choices, synthesize a constraint that forces the
//!    next generation to try a geometrically orthogonal basis family.

use serde::{Deserialize, Serialize};

use super::immune::{AntiMorphism, EscapeStrategy};
use super::sieve::TrapDetector;
use super::topos::CohomologicalObstruction;
use super::trace::AntiMorphismConstraint;

// ---------------------------------------------------------------------------
// 1. GeometricFailureMode — what went wrong geometrically
// ---------------------------------------------------------------------------

/// A classified geometric failure mode from Hamiltonian analysis.
///
/// These are NOT trap patterns (string-level). They are structural
/// properties of the lattice/Hamiltonian that caused the sign problem.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum GeometricFailureMode {
    /// A specific cycle in the lattice graph carries frustrated (odd) parity.
    /// Fields: cycle edge indices, H¹ dimension contribution
    FrustratedCycle {
        /// Edge indices forming the frustrated cycle
        cycle_edges: Vec<usize>,
        /// Number of odd-parity edges in this cycle
        odd_edge_count: usize,
        /// Total cycle length
        cycle_length: usize,
    },

    /// Parity composition along a hopping path violates expected statistics.
    /// The fermion sign accumulated along a path disagrees with the
    /// winding number parity.
    ParityPathViolation {
        /// The path (vertex sequence)
        path: Vec<usize>,
        /// Expected parity from winding
        expected_parity_odd: bool,
        /// Actual parity from hopping signs
        actual_parity_odd: bool,
    },

    /// The stabilizer entropy (magic gap) is too large for perturbative methods.
    /// M_gap > threshold indicates the sign problem has deep topological protection.
    LargeStabilizerEntropy {
        /// The magic gap value
        m_gap: f64,
        /// H¹ dimension (number of independent frustrated cycles)
        h1_dim: usize,
        /// Threshold that was exceeded
        threshold: f64,
    },

    /// Sign problem persists across multiple basis rotations.
    /// The obstruction is basis-independent (genuine topological invariant).
    BasisIndependentObstruction {
        /// Number of basis rotations attempted
        bases_tried: usize,
        /// H¹ dimension (invariant across all bases)
        h1_dim: usize,
        /// Minimum sign severity across all bases
        min_sign_severity: f64,
    },

    /// Non-bipartite lattice geometry makes stoquastic transformation impossible.
    NonBipartiteLattice {
        /// Smallest odd cycle length found
        smallest_odd_cycle: usize,
        /// Total number of odd cycles
        odd_cycle_count: usize,
    },
}

// ---------------------------------------------------------------------------
// 2. HamiltonianAntibody — the synthesized constraint
// ---------------------------------------------------------------------------

/// A constraint synthesized from geometric analysis of a Hamiltonian.
///
/// This is more targeted than generic `AntiMorphismConstraint` because
/// it carries the actual geometric evidence (cycle indices, parity paths)
/// that caused the sign problem.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HamiltonianAntibody {
    /// Unique identifier
    pub id: String,
    /// The geometric failure mode this antibody targets
    pub failure_mode: GeometricFailureMode,
    /// The anti-morphism constraint to inject into the next generation
    pub constraint: AntiMorphismConstraint,
    /// The system-wide anti-morphism to register in the forge
    pub anti_morphism: AntiMorphism,
    /// Severity [0.0, 1.0] — how strongly this should constrain evolution
    pub severity: f64,
}

// ---------------------------------------------------------------------------
// 3. HamiltonianAntibodyEngine — the synthesis engine
// ---------------------------------------------------------------------------

/// Engine that inspects geometric failure modes and synthesizes targeted antibodies.
///
/// Usage:
/// ```text
/// // In forge.observe_outcome(), after sign detection:
/// let failures = HamiltonianAntibodyEngine::diagnose(&outcome, &bridge);
/// for failure in &failures {
///     let antibody = HamiltonianAntibodyEngine::synthesize(morphism_id, failure);
///     forge.register_anti_morphism(antibody.anti_morphism);
///     child.active_antibodies.push(antibody.constraint);
/// }
/// ```
pub struct HamiltonianAntibodyEngine;

impl HamiltonianAntibodyEngine {
    /// Diagnose geometric failure modes from outcome alerts and optional bridge data.
    ///
    /// Inspects trap alerts for FSP-specific patterns and classifies the
    /// underlying geometric cause.
    pub fn diagnose_from_alerts(
        alerts: &[super::sieve::TrapAlert],
        h1_dim: Option<usize>,
        frustrated_cycles: Option<&[Vec<usize>]>,
    ) -> Vec<GeometricFailureMode> {
        let mut failures = Vec::new();

        for alert in alerts {
            match alert.detector {
                TrapDetector::FixedNodeApproximation
                | TrapDetector::ConstrainedPathMonteCarlo => {
                    // These traps indicate the morphism tried to approximate
                    // around a frustrated cycle. If we have cycle data, identify it.
                    if let Some(cycles) = frustrated_cycles {
                        for cycle in cycles {
                            // Each cycle from the H¹ basis is frustrated
                            failures.push(GeometricFailureMode::FrustratedCycle {
                                cycle_edges: cycle.clone(),
                                odd_edge_count: 1, // At least one odd edge per frustrated cycle
                                cycle_length: cycle.len(),
                            });
                        }
                    } else if let Some(dim) = h1_dim {
                        if dim > 0 {
                            // No specific cycle data, but H¹ > 0 means frustration exists
                            failures.push(GeometricFailureMode::LargeStabilizerEntropy {
                                m_gap: alert.severity as f64,
                                h1_dim: dim,
                                threshold: 0.5,
                            });
                        }
                    }
                }
                TrapDetector::ClassicalSignAnsatz
                | TrapDetector::TopologicalBerryPhaseOmission => {
                    // These traps indicate the morphism ignored the topological
                    // protection of the sign problem. Likely basis-independent.
                    failures.push(GeometricFailureMode::BasisIndependentObstruction {
                        bases_tried: 1,
                        h1_dim: h1_dim.unwrap_or(1),
                        min_sign_severity: alert.severity as f64,
                    });
                }
                TrapDetector::SignSmoothingRegression
                | TrapDetector::CanonicalMCRegression => {
                    // Smoothing/averaging traps → non-bipartite lattice
                    if let Some(cycles) = frustrated_cycles {
                        let odd_count = cycles.len();
                        let smallest = cycles.iter().map(|c| c.len()).min().unwrap_or(3);
                        failures.push(GeometricFailureMode::NonBipartiteLattice {
                            smallest_odd_cycle: smallest,
                            odd_cycle_count: odd_count,
                        });
                    }
                }
                TrapDetector::QuantumInterferenceErased => {
                    // Fatal: quantum interference destroyed → large stabilizer entropy
                    failures.push(GeometricFailureMode::LargeStabilizerEntropy {
                        m_gap: 1.0, // Maximum severity
                        h1_dim: h1_dim.unwrap_or(1),
                        threshold: 0.3,
                    });
                }
                _ => {} // Non-FSP traps handled by generic AntiMorphismConstraint
            }
        }

        failures
    }

    /// Synthesize a targeted antibody from a classified geometric failure mode.
    ///
    /// The antibody carries:
    /// 1. An `AntiMorphismConstraint` for the child morphism's `active_antibodies`
    /// 2. An `AntiMorphism` for the forge's system-wide immune registry
    pub fn synthesize(
        morphism_id: &str,
        failure: &GeometricFailureMode,
        antibody_counter: &mut u32,
    ) -> HamiltonianAntibody {
        *antibody_counter += 1;
        let id = format!("ham-ab-{}-{}", morphism_id, antibody_counter);

        match failure {
            GeometricFailureMode::FrustratedCycle { cycle_edges, odd_edge_count, cycle_length } => {
                let severity = (*odd_edge_count as f64 / *cycle_length as f64).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![TrapDetector::FixedNodeApproximation],
                    format!("frustrated-cycle-len{}", cycle_length),
                    EscapeStrategy::FormalismShift,
                );
                anti_morphism.forbid("gauge transform");
                anti_morphism.forbid("basis rotation removes sign");
                anti_morphism.forbid(&format!("cycle length {} is even", cycle_length));
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: super::trace::TrapSignature {
                        dominant_trap: TrapDetector::FixedNodeApproximation,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 50.0 * severity,
                        detector_profile: vec![TrapDetector::FixedNodeApproximation],
                        evidence_samples: vec![format!(
                            "Frustrated cycle: {} edges, {} odd",
                            cycle_edges.len(), odd_edge_count
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonTrivialHolonomy,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::FixedNodeApproximation,
                        TrapDetector::ClassicalSignAnsatz,
                    ],
                    mandatory_outputs: vec![
                        "FrustratedCycleAcknowledgement".into(),
                        "NonPerturbativeApproach".into(),
                    ],
                    minimum_resource_burn: Some(super::topos::AffineResourceCost {
                        computation_cycles: 5,
                        cohomological_complexity: 3,
                        standard_derivations_burned: 2,
                    }),
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody { id, failure_mode: failure.clone(), constraint, anti_morphism, severity }
            }

            GeometricFailureMode::ParityPathViolation { path, expected_parity_odd, actual_parity_odd } => {
                let severity = 0.8;

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![TrapDetector::ClassicalSignAnsatz],
                    format!("parity-violation-path-len{}", path.len()),
                    EscapeStrategy::DimensionalGrounding,
                );
                anti_morphism.forbid("ignore fermion statistics");
                anti_morphism.forbid("classical parity");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: super::trace::TrapSignature {
                        dominant_trap: TrapDetector::ClassicalSignAnsatz,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 40.0,
                        detector_profile: vec![TrapDetector::ClassicalSignAnsatz],
                        evidence_samples: vec![format!(
                            "Parity violation: path len {}, expected odd={}, actual odd={}",
                            path.len(), expected_parity_odd, actual_parity_odd
                        )],
                    },
                    forbidden_topology: vec![CohomologicalObstruction::SignSmoothingForbidden],
                    enforced_invariants: vec![],
                    round_protocol_override: None,
                    additional_detectors: vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                    ],
                    mandatory_outputs: vec![
                        "ExplicitParityTracking".into(),
                        "AnticommutationVerification".into(),
                    ],
                    minimum_resource_burn: None,
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody { id, failure_mode: failure.clone(), constraint, anti_morphism, severity }
            }

            GeometricFailureMode::LargeStabilizerEntropy { m_gap, h1_dim, threshold } => {
                let severity = (*m_gap / threshold.max(0.01)).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::QuantumInterferenceErased,
                        TrapDetector::ExactDiagSaturationRegression,
                    ],
                    format!("stabilizer-entropy-h1={}-mgap={:.2}", h1_dim, m_gap),
                    EscapeStrategy::OrthonormalRotation,
                );
                anti_morphism.forbid("perturbative expansion");
                anti_morphism.forbid("small coupling");
                anti_morphism.forbid("mean field");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: super::trace::TrapSignature {
                        dominant_trap: TrapDetector::QuantumInterferenceErased,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 100.0 * severity,
                        detector_profile: vec![
                            TrapDetector::QuantumInterferenceErased,
                            TrapDetector::ExactDiagSaturationRegression,
                        ],
                        evidence_samples: vec![format!(
                            "Large stabilizer entropy: M_gap={:.3}, H¹ dim={}, threshold={}",
                            m_gap, h1_dim, threshold
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonPerturbativeVacuum,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::QuantumInterferenceErased,
                        TrapDetector::SignSmoothingRegression,
                    ],
                    mandatory_outputs: vec![
                        "NonPerturbativeMethodJustification".into(),
                        "StabilizerEntropyAcknowledgement".into(),
                        "SignCoherenceProof".into(),
                    ],
                    minimum_resource_burn: Some(super::topos::AffineResourceCost {
                        computation_cycles: 15,
                        cohomological_complexity: 5,
                        standard_derivations_burned: 3,
                    }),
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody { id, failure_mode: failure.clone(), constraint, anti_morphism, severity }
            }

            GeometricFailureMode::BasisIndependentObstruction { bases_tried, h1_dim, min_sign_severity } => {
                let severity = *min_sign_severity;

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                    ],
                    format!("basis-independent-h1={}-bases={}", h1_dim, bases_tried),
                    EscapeStrategy::OrthonormalRotation,
                );
                anti_morphism.forbid("basis rotation solves sign");
                anti_morphism.forbid("single-particle basis");
                anti_morphism.forbid("unitary transform removes sign");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: super::trace::TrapSignature {
                        dominant_trap: TrapDetector::TopologicalBerryPhaseOmission,
                        frequency: 1.0,
                        average_round_of_failure: 2.0,
                        lineage_span: *bases_tried,
                        cost_burden: 80.0 * severity,
                        detector_profile: vec![
                            TrapDetector::ClassicalSignAnsatz,
                            TrapDetector::TopologicalBerryPhaseOmission,
                        ],
                        evidence_samples: vec![format!(
                            "Basis-independent obstruction: {} bases tried, H¹={}, min severity={:.3}",
                            bases_tried, h1_dim, min_sign_severity
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonTrivialHolonomy,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                        TrapDetector::QuantumInterferenceErased,
                    ],
                    mandatory_outputs: vec![
                        "TopologicalObstructionProof".into(),
                        "BasisIndependenceVerification".into(),
                        "CohomologicalClassification".into(),
                    ],
                    minimum_resource_burn: Some(super::topos::AffineResourceCost {
                        computation_cycles: 10,
                        cohomological_complexity: 5,
                        standard_derivations_burned: 3,
                    }),
                    solution_shape_override: Some("ProofStructure".into()),
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody { id, failure_mode: failure.clone(), constraint, anti_morphism, severity }
            }

            GeometricFailureMode::NonBipartiteLattice { smallest_odd_cycle, odd_cycle_count } => {
                let severity = (1.0 - 1.0 / (*odd_cycle_count as f64 + 1.0)).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::SignSmoothingRegression,
                        TrapDetector::CanonicalMCRegression,
                    ],
                    format!("non-bipartite-odd{}-min{}", odd_cycle_count, smallest_odd_cycle),
                    EscapeStrategy::AntiTextbookMode,
                );
                anti_morphism.forbid("bipartite decomposition");
                anti_morphism.forbid("stoquastic transformation");
                anti_morphism.forbid("sign reweighting");
                anti_morphism.forbid("Marshall sign rule");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: super::trace::TrapSignature {
                        dominant_trap: TrapDetector::SignSmoothingRegression,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 60.0,
                        detector_profile: vec![
                            TrapDetector::SignSmoothingRegression,
                            TrapDetector::CanonicalMCRegression,
                        ],
                        evidence_samples: vec![format!(
                            "Non-bipartite lattice: {} odd cycles, smallest length {}",
                            odd_cycle_count, smallest_odd_cycle
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: None,
                    additional_detectors: vec![
                        TrapDetector::SignSmoothingRegression,
                        TrapDetector::CanonicalMCRegression,
                        TrapDetector::FixedNodeApproximation,
                    ],
                    mandatory_outputs: vec![
                        "NonBipartiteAcknowledgement".into(),
                        "FrustrationGeometryAnalysis".into(),
                    ],
                    minimum_resource_burn: None,
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody { id, failure_mode: failure.clone(), constraint, anti_morphism, severity }
            }
        }
    }

    /// Batch-synthesize antibodies from multiple detected failure modes.
    ///
    /// Deduplicates by failure mode type to avoid redundant constraints.
    pub fn synthesize_batch(
        morphism_id: &str,
        failures: &[GeometricFailureMode],
    ) -> Vec<HamiltonianAntibody> {
        let mut counter = 0u32;
        let mut seen_types = std::collections::HashSet::new();
        let mut antibodies = Vec::new();

        for failure in failures {
            let type_key = match failure {
                GeometricFailureMode::FrustratedCycle { .. } => "frustrated_cycle",
                GeometricFailureMode::ParityPathViolation { .. } => "parity_violation",
                GeometricFailureMode::LargeStabilizerEntropy { .. } => "stabilizer_entropy",
                GeometricFailureMode::BasisIndependentObstruction { .. } => "basis_independent",
                GeometricFailureMode::NonBipartiteLattice { .. } => "non_bipartite",
            };

            if seen_types.insert(type_key.to_string()) {
                antibodies.push(Self::synthesize(morphism_id, failure, &mut counter));
            }
        }

        antibodies
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompt::sieve::TrapAlert;

    #[test]
    fn test_diagnose_fixed_node_with_cycles() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::FixedNodeApproximation,
            severity: 0.8,
            evidence: "fixed node".into(),
            historical_context: "".into(),
            round: 1,
        }];

        let frustrated_cycles = vec![vec![0, 1, 2]]; // Triangle
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(1),
            Some(&frustrated_cycles),
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::FrustratedCycle { cycle_length: 3, .. }
        ));
    }

    #[test]
    fn test_diagnose_classical_sign_ansatz() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::ClassicalSignAnsatz,
            severity: 0.7,
            evidence: "classical sign".into(),
            historical_context: "".into(),
            round: 2,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(2),
            None,
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::BasisIndependentObstruction { h1_dim: 2, .. }
        ));
    }

    #[test]
    fn test_diagnose_quantum_interference_erased() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::QuantumInterferenceErased,
            severity: 0.9,
            evidence: "interference destroyed".into(),
            historical_context: "".into(),
            round: 1,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(3),
            None,
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::LargeStabilizerEntropy { m_gap, h1_dim: 3, .. }
            if (*m_gap - 1.0).abs() < 1e-10
        ));
    }

    #[test]
    fn test_synthesize_frustrated_cycle_antibody() {
        let failure = GeometricFailureMode::FrustratedCycle {
            cycle_edges: vec![0, 1, 2],
            odd_edge_count: 1,
            cycle_length: 3,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-1", &failure, &mut counter);

        assert_eq!(antibody.id, "ham-ab-morph-1-1");
        assert!(!antibody.anti_morphism.forbidden_patterns.is_empty());
        assert!(antibody.anti_morphism.forbidden_patterns.contains(&"gauge transform".to_string()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"FrustratedCycleAcknowledgement".into()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"NonPerturbativeApproach".into()));
        assert!(!antibody.constraint.forbidden_topology.is_empty());
    }

    #[test]
    fn test_synthesize_large_stabilizer_entropy() {
        let failure = GeometricFailureMode::LargeStabilizerEntropy {
            m_gap: 0.8,
            h1_dim: 3,
            threshold: 0.5,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-2", &failure, &mut counter);

        assert!(antibody.severity > 1.0 - 1e-10); // 0.8 / 0.5 clamped to 1.0
        assert!(antibody.anti_morphism.forbidden_patterns.contains(&"perturbative expansion".to_string()));
        assert!(antibody.anti_morphism.forbidden_patterns.contains(&"mean field".to_string()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"NonPerturbativeMethodJustification".into()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"SignCoherenceProof".into()));
    }

    #[test]
    fn test_synthesize_non_bipartite() {
        let failure = GeometricFailureMode::NonBipartiteLattice {
            smallest_odd_cycle: 3,
            odd_cycle_count: 4,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-3", &failure, &mut counter);

        assert!(antibody.anti_morphism.forbidden_patterns.contains(&"bipartite decomposition".to_string()));
        assert!(antibody.anti_morphism.forbidden_patterns.contains(&"Marshall sign rule".to_string()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"NonBipartiteAcknowledgement".into()));
    }

    #[test]
    fn test_synthesize_basis_independent() {
        let failure = GeometricFailureMode::BasisIndependentObstruction {
            bases_tried: 5,
            h1_dim: 2,
            min_sign_severity: 0.7,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-4", &failure, &mut counter);

        assert!(antibody.anti_morphism.forbidden_patterns.contains(&"basis rotation solves sign".to_string()));
        assert_eq!(antibody.constraint.solution_shape_override, Some("ProofStructure".into()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"TopologicalObstructionProof".into()));
    }

    #[test]
    fn test_batch_deduplicates() {
        let failures = vec![
            GeometricFailureMode::FrustratedCycle {
                cycle_edges: vec![0, 1, 2],
                odd_edge_count: 1,
                cycle_length: 3,
            },
            GeometricFailureMode::FrustratedCycle {
                cycle_edges: vec![3, 4, 5],
                odd_edge_count: 1,
                cycle_length: 3,
            },
            GeometricFailureMode::LargeStabilizerEntropy {
                m_gap: 0.8,
                h1_dim: 2,
                threshold: 0.5,
            },
        ];

        let antibodies = HamiltonianAntibodyEngine::synthesize_batch("morph-5", &failures);
        // Should deduplicate the two FrustratedCycle failures
        assert_eq!(antibodies.len(), 2);
    }

    #[test]
    fn test_parity_violation_antibody() {
        let failure = GeometricFailureMode::ParityPathViolation {
            path: vec![0, 1, 2, 3],
            expected_parity_odd: true,
            actual_parity_odd: false,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-6", &failure, &mut counter);

        assert!(antibody.anti_morphism.forbidden_patterns.contains(&"ignore fermion statistics".to_string()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"ExplicitParityTracking".into()));
        assert!(antibody.constraint.mandatory_outputs.contains(&"AnticommutationVerification".into()));
    }

    #[test]
    fn test_diagnose_sign_smoothing_with_cycles() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::SignSmoothingRegression,
            severity: 0.6,
            evidence: "sign averaging".into(),
            historical_context: "".into(),
            round: 1,
        }];

        let frustrated_cycles = vec![vec![0, 1, 2], vec![3, 4, 5, 6, 7]];
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(2),
            Some(&frustrated_cycles),
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::NonBipartiteLattice {
                smallest_odd_cycle: 3,
                odd_cycle_count: 2,
            }
        ));
    }

    #[test]
    fn test_empty_alerts_produce_no_failures() {
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&[], None, None);
        assert!(failures.is_empty());
    }

    #[test]
    fn test_non_fsp_alerts_produce_no_failures() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::TextbookRegression,
            severity: 0.5,
            evidence: "textbook".into(),
            historical_context: "".into(),
            round: 1,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            None,
            None,
        );
        assert!(failures.is_empty());
    }
}
// --- end source: omega_engine_v0/hamiltonian_antibody.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hamiltonian_antibody.rs bytes=31839 sha256=bc22cb043666ad3a13cce0d527c0ac71e6255e24f43861abd0c7413c46b9dd9b

use serde::{Deserialize, Serialize};

use crate::omega_engine::omega_engine_immune::{AntiMorphism, EscapeStrategy};
use crate::omega_engine::omega_engine_sieve::TrapDetector;
use crate::omega_engine::omega_engine_trace::AntiMorphismConstraint;
use crate::omega_engine::CohomologicalObstruction;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum GeometricFailureMode {
    FrustratedCycle {
        cycle_edges: Vec<usize>,
        odd_edge_count: usize,
        cycle_length: usize,
    },

    ParityPathViolation {
        path: Vec<usize>,
        expected_parity_odd: bool,
        actual_parity_odd: bool,
    },

    LargeStabilizerEntropy {
        m_gap: f64,
        h1_dim: usize,
        threshold: f64,
    },

    BasisIndependentObstruction {
        bases_tried: usize,
        h1_dim: usize,
        min_sign_severity: f64,
    },

    NonBipartiteLattice {
        smallest_odd_cycle: usize,
        odd_cycle_count: usize,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HamiltonianAntibody {
    pub id: String,
    pub failure_mode: GeometricFailureMode,
    pub constraint: AntiMorphismConstraint,
    pub anti_morphism: AntiMorphism,
    pub severity: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct AblationBlueprint {
    pub target_nodes: Vec<String>,
    pub ablation_reason: String,
    pub stable_norm: f64,
}

pub struct HamiltonianAntibodyEngine;

impl HamiltonianAntibodyEngine {
    pub fn diagnose_from_alerts(
        alerts: &[crate::omega_engine::omega_engine_sieve::TrapAlert],
        h1_dim: Option<usize>,
        frustrated_cycles: Option<&[Vec<usize>]>,
    ) -> Vec<GeometricFailureMode> {
        alerts
            .iter()
            .flat_map(|alert| -> Vec<GeometricFailureMode> {
                match alert.detector {
                    TrapDetector::FixedNodeApproximation
                    | TrapDetector::ConstrainedPathMonteCarlo => {
                        if let Some(cycles) = frustrated_cycles {
                            cycles
                                .iter()
                                .map(|cycle| {
                                    GeometricFailureMode::FrustratedCycle {
                                        cycle_edges: cycle.clone(),
                                        odd_edge_count: 1, // At least one odd edge per frustrated cycle
                                        cycle_length: cycle.len(),
                                    }
                                })
                                .collect()
                        } else if let Some(dim) = h1_dim {
                            if dim > 0 {
                                vec![GeometricFailureMode::LargeStabilizerEntropy {
                                    m_gap: alert.severity,
                                    h1_dim: dim,
                                    threshold: 0.5,
                                }]
                            } else {
                                vec![]
                            }
                        } else {
                            vec![]
                        }
                    }
                    TrapDetector::ClassicalSignAnsatz
                    | TrapDetector::TopologicalBerryPhaseOmission => {
                        vec![GeometricFailureMode::BasisIndependentObstruction {
                            bases_tried: 1,
                            h1_dim: h1_dim.unwrap_or(1),
                            min_sign_severity: alert.severity,
                        }]
                    }
                    TrapDetector::SignSmoothingRegression | TrapDetector::CanonicalMCRegression => {
                        frustrated_cycles
                            .map(|cycles| {
                                let odd_count = cycles.len();
                                let smallest = cycles.iter().map(|c| c.len()).min().unwrap_or(3);
                                GeometricFailureMode::NonBipartiteLattice {
                                    smallest_odd_cycle: smallest,
                                    odd_cycle_count: odd_count,
                                }
                            })
                            .into_iter()
                            .collect()
                    }
                    TrapDetector::QuantumInterferenceErased => {
                        vec![GeometricFailureMode::LargeStabilizerEntropy {
                            m_gap: 1.0, // Maximum severity
                            h1_dim: h1_dim.unwrap_or(1),
                            threshold: 0.3,
                        }]
                    }
                    _ => vec![], // Non-FSP traps handled by generic AntiMorphismConstraint
                }
            })
            .collect()
    }

    pub fn synthesize(
        morphism_id: &str,
        failure: &GeometricFailureMode,
        antibody_counter: &mut u32,
    ) -> HamiltonianAntibody {
        *antibody_counter += 1;
        let id = format!("ham-ab-{}-{}", morphism_id, antibody_counter);

        match failure {
            GeometricFailureMode::FrustratedCycle {
                cycle_edges,
                odd_edge_count,
                cycle_length,
            } => {
                let severity = (*odd_edge_count as f64 / *cycle_length as f64).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![TrapDetector::FixedNodeApproximation],
                    format!("frustrated-cycle-len{}", cycle_length),
                    EscapeStrategy::FormalismShift,
                    0.0,
                );
                anti_morphism.forbid("gauge transform");
                anti_morphism.forbid("basis rotation removes sign");
                anti_morphism.forbid(&format!("cycle length {} is even", cycle_length));
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::FixedNodeApproximation,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 50.0 * severity,
                        detector_profile: vec![TrapDetector::FixedNodeApproximation],
                        evidence_samples: vec![format!(
                            "Frustrated cycle: {} edges, {} odd",
                            cycle_edges.len(),
                            odd_edge_count
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonTrivialHolonomy,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::FixedNodeApproximation,
                        TrapDetector::ClassicalSignAnsatz,
                    ],
                    mandatory_outputs: vec![
                        "FrustratedCycleAcknowledgement".into(),
                        "NonPerturbativeApproach".into(),
                    ],
                    minimum_resource_burn: Some(crate::omega_engine::AffineResourceCost {
                        computation_cycles: 5,
                        cohomological_complexity: 3,
                        standard_derivations_burned: 2,
                    }),
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::ParityPathViolation {
                path,
                expected_parity_odd,
                actual_parity_odd,
            } => {
                let severity = 0.8;

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![TrapDetector::ClassicalSignAnsatz],
                    format!("parity-violation-path-len{}", path.len()),
                    EscapeStrategy::DimensionalGrounding,
                    0.0,
                );
                anti_morphism.forbid("ignore fermion statistics");
                anti_morphism.forbid("classical parity");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::ClassicalSignAnsatz,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 40.0,
                        detector_profile: vec![TrapDetector::ClassicalSignAnsatz],
                        evidence_samples: vec![format!(
                            "Parity violation: path len {}, expected odd={}, actual odd={}",
                            path.len(),
                            expected_parity_odd,
                            actual_parity_odd
                        )],
                    },
                    forbidden_topology: vec![CohomologicalObstruction::SignSmoothingForbidden],
                    enforced_invariants: vec![],
                    round_protocol_override: None,
                    additional_detectors: vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                    ],
                    mandatory_outputs: vec![
                        "ExplicitParityTracking".into(),
                        "AnticommutationVerification".into(),
                    ],
                    minimum_resource_burn: None,
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::LargeStabilizerEntropy {
                m_gap,
                h1_dim,
                threshold,
            } => {
                let severity = (*m_gap / threshold.max(0.01)).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::QuantumInterferenceErased,
                        TrapDetector::ExactDiagSaturationRegression,
                    ],
                    format!("stabilizer-entropy-h1={}-mgap={:.2}", h1_dim, m_gap),
                    EscapeStrategy::OrthonormalRotation {
                        orthogonal_vector: vec![],
                    },
                    0.0,
                );
                anti_morphism.forbid("perturbative expansion");
                anti_morphism.forbid("small coupling");
                anti_morphism.forbid("mean field");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::QuantumInterferenceErased,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 100.0 * severity,
                        detector_profile: vec![
                            TrapDetector::QuantumInterferenceErased,
                            TrapDetector::ExactDiagSaturationRegression,
                        ],
                        evidence_samples: vec![format!(
                            "Large stabilizer entropy: M_gap={:.3}, H1 dim={}, threshold={}",
                            m_gap, h1_dim, threshold
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonPerturbativeVacuum,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::QuantumInterferenceErased,
                        TrapDetector::SignSmoothingRegression,
                    ],
                    mandatory_outputs: vec![
                        "NonPerturbativeMethodJustification".into(),
                        "StabilizerEntropyAcknowledgement".into(),
                        "SignCoherenceProof".into(),
                    ],
                    minimum_resource_burn: Some(crate::omega_engine::AffineResourceCost {
                        computation_cycles: 15,
                        cohomological_complexity: 5,
                        standard_derivations_burned: 3,
                    }),
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::BasisIndependentObstruction {
                bases_tried,
                h1_dim,
                min_sign_severity,
            } => {
                let severity = *min_sign_severity;

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                    ],
                    format!("basis-independent-h1={}-bases={}", h1_dim, bases_tried),
                    EscapeStrategy::OrthonormalRotation {
                        orthogonal_vector: vec![],
                    },
                    0.0,
                );
                anti_morphism.forbid("basis rotation solves sign");
                anti_morphism.forbid("single-particle basis");
                anti_morphism.forbid("unitary transform removes sign");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::TopologicalBerryPhaseOmission,
                        frequency: 1.0,
                        average_round_of_failure: 2.0,
                        lineage_span: *bases_tried,
                        cost_burden: 80.0 * severity,
                        detector_profile: vec![
                            TrapDetector::ClassicalSignAnsatz,
                            TrapDetector::TopologicalBerryPhaseOmission,
                        ],
                        evidence_samples: vec![format!(
                            "Basis-independent obstruction: {} bases tried, H1={}, min severity={:.3}",
                            bases_tried, h1_dim, min_sign_severity
                        )],
                    },
                    forbidden_topology: vec![
                        CohomologicalObstruction::SignSmoothingForbidden,
                        CohomologicalObstruction::NonTrivialHolonomy,
                    ],
                    enforced_invariants: vec![],
                    round_protocol_override: Some(3),
                    additional_detectors: vec![
                        TrapDetector::ClassicalSignAnsatz,
                        TrapDetector::TopologicalBerryPhaseOmission,
                        TrapDetector::QuantumInterferenceErased,
                    ],
                    mandatory_outputs: vec![
                        "TopologicalObstructionProof".into(),
                        "BasisIndependenceVerification".into(),
                        "CohomologicalClassification".into(),
                    ],
                    minimum_resource_burn: Some(crate::omega_engine::AffineResourceCost {
                        computation_cycles: 10,
                        cohomological_complexity: 5,
                        standard_derivations_burned: 3,
                    }),
                    solution_shape_override: Some("ProofStructure".into()),
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }

            GeometricFailureMode::NonBipartiteLattice {
                smallest_odd_cycle,
                odd_cycle_count,
            } => {
                let severity = (1.0 - 1.0 / (*odd_cycle_count as f64 + 1.0)).min(1.0);

                let mut anti_morphism = AntiMorphism::new(
                    id.clone(),
                    morphism_id.to_string(),
                    vec![
                        TrapDetector::SignSmoothingRegression,
                        TrapDetector::CanonicalMCRegression,
                    ],
                    format!(
                        "non-bipartite-odd{}-min{}",
                        odd_cycle_count, smallest_odd_cycle
                    ),
                    EscapeStrategy::AntiTextbookMode,
                    0.0,
                );
                anti_morphism.forbid("bipartite decomposition");
                anti_morphism.forbid("stoquastic transformation");
                anti_morphism.forbid("sign reweighting");
                anti_morphism.forbid("Marshall sign rule");
                anti_morphism.immune_strength = severity;

                let constraint = AntiMorphismConstraint {
                    target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                        dominant_trap: TrapDetector::SignSmoothingRegression,
                        frequency: 1.0,
                        average_round_of_failure: 1.0,
                        lineage_span: 1,
                        cost_burden: 60.0,
                        detector_profile: vec![
                            TrapDetector::SignSmoothingRegression,
                            TrapDetector::CanonicalMCRegression,
                        ],
                        evidence_samples: vec![format!(
                            "Non-bipartite lattice: {} odd cycles, smallest length {}",
                            odd_cycle_count, smallest_odd_cycle
                        )],
                    },
                    forbidden_topology: vec![CohomologicalObstruction::SignSmoothingForbidden],
                    enforced_invariants: vec![],
                    round_protocol_override: None,
                    additional_detectors: vec![
                        TrapDetector::SignSmoothingRegression,
                        TrapDetector::CanonicalMCRegression,
                        TrapDetector::FixedNodeApproximation,
                    ],
                    mandatory_outputs: vec![
                        "NonBipartiteAcknowledgement".into(),
                        "FrustrationGeometryAnalysis".into(),
                    ],
                    minimum_resource_burn: None,
                    solution_shape_override: None,
                    intent_override: None,
                    target_dimension: None,
                    constraint_type: None,
                    strength: None,
                };

                HamiltonianAntibody {
                    id,
                    failure_mode: failure.clone(),
                    constraint,
                    anti_morphism,
                    severity,
                }
            }
        }
    }

    pub fn synthesize_batch(
        morphism_id: &str,
        failures: &[GeometricFailureMode],
    ) -> Vec<HamiltonianAntibody> {
        let mut counter = 0u32;
        let mut seen_types = std::collections::HashSet::new();

        failures
            .iter()
            .filter_map(|failure| {
                let type_key = match failure {
                    GeometricFailureMode::FrustratedCycle { .. } => "frustrated_cycle",
                    GeometricFailureMode::ParityPathViolation { .. } => "parity_violation",
                    GeometricFailureMode::LargeStabilizerEntropy { .. } => "stabilizer_entropy",
                    GeometricFailureMode::BasisIndependentObstruction { .. } => "basis_independent",
                    GeometricFailureMode::NonBipartiteLattice { .. } => "non_bipartite",
                };

                seen_types
                    .insert(type_key.to_string())
                    .then(|| Self::synthesize(morphism_id, failure, &mut counter))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sieve::TrapAlert;

    #[test]
    fn test_diagnose_fixed_node_with_cycles() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::FixedNodeApproximation,
            severity: 0.8,
            evidence: "fixed node".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let frustrated_cycles = vec![vec![0, 1, 2]]; // Triangle
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(1),
            Some(&frustrated_cycles),
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::FrustratedCycle {
                cycle_length: 3,
                ..
            }
        ));
    }

    #[test]
    fn test_diagnose_classical_sign_ansatz() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::ClassicalSignAnsatz,
            severity: 0.7,
            evidence: "classical sign".into(),
            historical_context: "".into(),
            round: 2,
            lambda_subgraph: None,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&alerts, Some(2), None);

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::BasisIndependentObstruction { h1_dim: 2, .. }
        ));
    }

    #[test]
    fn test_diagnose_quantum_interference_erased() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::QuantumInterferenceErased,
            severity: 0.9,
            evidence: "interference destroyed".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&alerts, Some(3), None);

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::LargeStabilizerEntropy { m_gap, h1_dim: 3, .. }
            if (*m_gap - 1.0).abs() < 1e-10
        ));
    }

    #[test]
    fn test_synthesize_frustrated_cycle_antibody() {
        let failure = GeometricFailureMode::FrustratedCycle {
            cycle_edges: vec![0, 1, 2],
            odd_edge_count: 1,
            cycle_length: 3,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-1", &failure, &mut counter);

        assert_eq!(antibody.id, "ham-ab-morph-1-1");
        assert!(!antibody.anti_morphism.forbidden_patterns.is_empty());
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"gauge transform".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"FrustratedCycleAcknowledgement".into()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"NonPerturbativeApproach".into()));
        assert!(!antibody.constraint.forbidden_topology.is_empty());
    }

    #[test]
    fn test_synthesize_large_stabilizer_entropy() {
        let failure = GeometricFailureMode::LargeStabilizerEntropy {
            m_gap: 0.8,
            h1_dim: 3,
            threshold: 0.5,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-2", &failure, &mut counter);

        assert!(antibody.severity > 1.0 - 1e-10); // 0.8 / 0.5 clamped to 1.0
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"perturbative expansion".to_string()));
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"mean field".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"NonPerturbativeMethodJustification".into()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"SignCoherenceProof".into()));
    }

    #[test]
    fn test_synthesize_non_bipartite() {
        let failure = GeometricFailureMode::NonBipartiteLattice {
            smallest_odd_cycle: 3,
            odd_cycle_count: 4,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-3", &failure, &mut counter);

        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"bipartite decomposition".to_string()));
        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"Marshall sign rule".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"NonBipartiteAcknowledgement".into()));
    }

    #[test]
    fn test_synthesize_basis_independent() {
        let failure = GeometricFailureMode::BasisIndependentObstruction {
            bases_tried: 5,
            h1_dim: 2,
            min_sign_severity: 0.7,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-4", &failure, &mut counter);

        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"basis rotation solves sign".to_string()));
        assert_eq!(
            antibody.constraint.solution_shape_override,
            Some("ProofStructure".into())
        );
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"TopologicalObstructionProof".into()));
    }

    #[test]
    fn test_batch_deduplicates() {
        let failures = vec![
            GeometricFailureMode::FrustratedCycle {
                cycle_edges: vec![0, 1, 2],
                odd_edge_count: 1,
                cycle_length: 3,
            },
            GeometricFailureMode::FrustratedCycle {
                cycle_edges: vec![3, 4, 5],
                odd_edge_count: 1,
                cycle_length: 3,
            },
            GeometricFailureMode::LargeStabilizerEntropy {
                m_gap: 0.8,
                h1_dim: 2,
                threshold: 0.5,
            },
        ];

        let antibodies = HamiltonianAntibodyEngine::synthesize_batch("morph-5", &failures);
        assert_eq!(antibodies.len(), 2);
    }

    #[test]
    fn test_parity_violation_antibody() {
        let failure = GeometricFailureMode::ParityPathViolation {
            path: vec![0, 1, 2, 3],
            expected_parity_odd: true,
            actual_parity_odd: false,
        };

        let mut counter = 0;
        let antibody = HamiltonianAntibodyEngine::synthesize("morph-6", &failure, &mut counter);

        assert!(antibody
            .anti_morphism
            .forbidden_patterns
            .contains(&"ignore fermion statistics".to_string()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"ExplicitParityTracking".into()));
        assert!(antibody
            .constraint
            .mandatory_outputs
            .contains(&"AnticommutationVerification".into()));
    }

    #[test]
    fn test_diagnose_sign_smoothing_with_cycles() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::SignSmoothingRegression,
            severity: 0.6,
            evidence: "sign averaging".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let frustrated_cycles = vec![vec![0, 1, 2], vec![3, 4, 5, 6, 7]];
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
            &alerts,
            Some(2),
            Some(&frustrated_cycles),
        );

        assert_eq!(failures.len(), 1);
        assert!(matches!(
            &failures[0],
            GeometricFailureMode::NonBipartiteLattice {
                smallest_odd_cycle: 3,
                odd_cycle_count: 2,
            }
        ));
    }

    #[test]
    fn test_empty_alerts_produce_no_failures() {
        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&[], None, None);
        assert!(failures.is_empty());
    }

    #[test]
    fn test_non_fsp_alerts_produce_no_failures() {
        let alerts = vec![TrapAlert {
            detector: TrapDetector::TextbookRegression,
            severity: 0.5,
            evidence: "textbook".into(),
            historical_context: "".into(),
            round: 1,
            lambda_subgraph: None,
        }];

        let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(&alerts, None, None);
        assert!(failures.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__hamiltonian_antibody.rs
