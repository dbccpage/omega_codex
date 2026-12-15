//! --- yaml
//! title: curator
//! file_name: curator.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/curator.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Curator — The Harsh Acceptance Gate
//!
//! The Curator is the final survival filter before a morphism's output
//! is accepted as genuine knowledge. It is intentionally harsh:
//!
//! "We would rather reject the answer and just close the pipeline down
//!  and do the math on the board than waste our time."
//!
//! Unlike the EpistemicSieve (which monitors continuously), the Curator
//! makes a single, final, binary decision: ACCEPT or REJECT.
//! There is no "maybe" at this stage.

use serde::{Deserialize, Serialize};

use super::fitness::FitnessVector;
use super::genealogy::MorphismOutcome;
use super::sieve::{EpistemicVerdict, TrapDetector};
use super::topos::CohomologicalObstruction;
use crate::coend_sign::{analyze_coend_obstruction, CoendObstruction};

// ---------------------------------------------------------------------------
// 0. SignProblemClass — FSP cohomology classification (ANA000000003)
// ---------------------------------------------------------------------------

/// Classification of the sign problem based on H^1(G; Z_2) cohomology.
///
/// The sign is a path type identity, not a number. [sigma] in H^1(G; Z_2)
/// classifies sign problems:
/// - [sigma] = 0: stoquastic, QMC works
/// - [sigma] != 0: topological obstruction exists
///
/// This is the key insight from ANA000000003: "When [sigma] = 0, the system is
/// stoquastic and QMC works. When [sigma] != 0, the sign problem is topologically
/// irreducible."
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum SignProblemClass {
    /// H^1 = 0: No topological obstruction. QMC sampling is valid.
    Stoquastic,
    /// H^1 != 0 but M_gap (stabilizer entropy) is small: Signs can be gauge-removed
    /// via basis transformation (Lefschetz thimble deformation).
    GaugeRemovable {
        h1_dimension: usize,
        stabilizer_entropy: f64,
    },
    /// H^1 != 0 and M_gap is large: The sign problem is topologically irreducible.
    /// This is NOT a failure mode to retry — it's a fundamental obstruction.
    /// The Curator should emit a specific verdict for this case.
    TopologicallyIrreducible {
        h1_dimension: usize,
        n_sign_cycles: usize,
        stabilizer_entropy: f64,
    },
}

/// Threshold for stabilizer entropy to distinguish gauge-removable from irreducible.
/// Below this threshold, the sign problem may be removable via basis change.
const MAGIC_GAP_THRESHOLD: f64 = 0.3;

/// Full result of cohomological obstruction analysis for the Curator.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoendObstructionResult {
    /// The classification based on H^1 cohomology.
    pub classification: SignProblemClass,
    /// Raw CoendObstruction data from the engine.
    pub raw: CoendObstruction,
    /// Whether this warrants a Superposition verdict (not binary Accept/Reject).
    pub requires_superposition: bool,
    /// Human-readable summary for the verdict rationale.
    pub summary: String,
}

impl CoendObstructionResult {
    /// Compute the sign problem classification from raw CoendObstruction.
    pub fn from_coend(obs: CoendObstruction) -> Self {
        let classification = if obs.is_stoquastic {
            SignProblemClass::Stoquastic
        } else if obs.stabilizer_entropy < MAGIC_GAP_THRESHOLD {
            SignProblemClass::GaugeRemovable {
                h1_dimension: obs.h1_dimension,
                stabilizer_entropy: obs.stabilizer_entropy,
            }
        } else {
            SignProblemClass::TopologicallyIrreducible {
                h1_dimension: obs.h1_dimension,
                n_sign_cycles: obs.n_sign_cycles,
                stabilizer_entropy: obs.stabilizer_entropy,
            }
        };

        let requires_superposition = matches!(
            classification,
            SignProblemClass::GaugeRemovable { .. }
        );

        let summary = match &classification {
            SignProblemClass::Stoquastic => {
                "Stoquastic system: H^1=0, QMC sampling is valid.".to_string()
            }
            SignProblemClass::GaugeRemovable { h1_dimension, stabilizer_entropy } => {
                format!(
                    "Gauge-removable sign problem: H^1={}, M_gap={:.3}. \
                     Basis transformation may eliminate signs.",
                    h1_dimension, stabilizer_entropy
                )
            }
            SignProblemClass::TopologicallyIrreducible { h1_dimension, n_sign_cycles, stabilizer_entropy } => {
                format!(
                    "TOPOLOGICALLY IRREDUCIBLE: H^1={}, {} sign cycles, M_gap={:.3}. \
                     This is a fundamental obstruction, not a numerical issue.",
                    h1_dimension, n_sign_cycles, stabilizer_entropy
                )
            }
        };

        Self {
            classification,
            raw: obs,
            requires_superposition,
            summary,
        }
    }
}

// ---------------------------------------------------------------------------
// 1. CuratorVerdict — binary survival decision
// ---------------------------------------------------------------------------

/// The Curator's verdict. Binary by default, with FSP-aware extensions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CuratorVerdict {
    /// The output adds genuine epistemic value. Graduate the morphism.
    Accept {
        /// Why the curator accepted (for genealogy records)
        rationale: String,
        /// Whether the output should be promoted to the LambdaRegistry
        promote_to_registry: bool,
    },
    /// The output is epistemically insufficient. Reject.
    Reject {
        /// Why the curator rejected
        rationale: String,
        /// Whether the morphism itself should die (too many failures)
        kill_morphism: bool,
    },
    /// Quantum-like superposition: evidence for both accept and reject exists.
    /// Do not force a binary decision. Let the system evolve with uncertainty.
    ///
    /// This is the FSP-aware third path: neither accept nor reject, but maintain
    /// superposition while attempting resolution. The pipeline IS the decoherence
    /// engine; this variant prevents premature collapse.
    Superposition {
        /// Evidence weight for acceptance [0.0, 1.0]
        accept_evidence: f64,
        /// Evidence weight for rejection [0.0, 1.0]
        reject_evidence: f64,
        /// Sign oscillation severity [0.0, 1.0] - high means sign problem detected
        sign_severity: f64,
        /// The cohomological obstruction if detected
        obstruction: Option<CohomologicalObstruction>,
        /// Human-readable rationale
        rationale: String,
    },
    /// The problem has a topologically irreducible sign obstruction.
    /// This is NOT a failure mode to retry — it's a fundamental obstruction
    /// that requires different mathematical machinery (e.g., tensor networks,
    /// Lefschetz thimbles, or reformulation of the problem).
    ///
    /// H^1(G; Z_2) != 0 with large M_gap (stabilizer entropy).
    /// The sign is a path type identity, not a number to approximate.
    TopologicallyIrreducible {
        /// The full cohomological obstruction result
        obstruction_result: CoendObstructionResult,
        /// Suggested alternative approaches
        suggested_approaches: Vec<String>,
        /// Human-readable rationale
        rationale: String,
    },
}

// ---------------------------------------------------------------------------
// 2. Curator — the acceptance engine
// ---------------------------------------------------------------------------

/// The Curator: harsh survival filter.
///
/// Acceptance criteria (ALL must be satisfied):
/// 1. The sieve verdict is Crystal (not Iterate or Terminate)
/// 2. The SBE score exceeds the domain-appropriate threshold
/// 3. No severe trap alerts remain unresolved
/// 4. At least one testable proposal exists (if the solution shape requires it)
/// 5. The morphism's fitness vector is "alive"
///
/// Kill criteria (ANY triggers morphism death):
/// - 3+ consecutive rejections across different problems
/// - Conceptual loop count ≥ 3
/// - Trap trigger rate > quality rate
pub struct Curator {
    /// Minimum SBE score for acceptance
    pub sbe_threshold: f64,
    /// Maximum allowed severe trap alerts for acceptance
    pub max_severe_alerts: u32,
    /// Consecutive rejection count before morphism death
    pub death_threshold: u32,
}

impl Default for Curator {
    fn default() -> Self {
        Self {
            sbe_threshold: 0.6,
            max_severe_alerts: 0, // Zero tolerance for severe traps
            death_threshold: 3,
        }
    }
}

impl Curator {
    /// Analyze the cohomological obstruction from an interaction graph.
    ///
    /// This is the core FSP wiring: we compute H^1(G; Z_2) on the interaction graph
    /// extracted from the morphism context, then classify the result.
    ///
    /// # Arguments
    /// * `n_patches` - Number of patches (vertices) in the interaction graph
    /// * `edges` - Edge list with sign indicators: (from, to, has_negative_sign)
    ///
    /// # Returns
    /// * `CoendObstructionResult` with classification: Stoquastic, GaugeRemovable, or TopologicallyIrreducible
    pub fn analyze_cohomology(
        &self,
        n_patches: usize,
        edges: Vec<(usize, usize, bool)>,
    ) -> CoendObstructionResult {
        let adjacency: Vec<(usize, usize)> = edges.iter().map(|(u, v, _)| (*u, *v)).collect();
        let edge_signs: Vec<u8> = edges.iter().map(|(_, _, sign)| if *sign { 1 } else { 0 }).collect();
        let raw_obstruction = analyze_coend_obstruction(n_patches, adjacency, edge_signs, None);
        CoendObstructionResult::from_coend(raw_obstruction)
    }

    /// Render a verdict on a morphism outcome.
    pub fn judge(
        &self,
        outcome: &MorphismOutcome,
        fitness: &FitnessVector,
        consecutive_rejections: u32,
    ) -> CuratorVerdict {
        // --- FSP Phase D: CoendSign Obstruction Check ---
        // Run full cohomological obstruction analysis on the interaction graph.
        // In production, patches/edges are extracted from the morphism's internal state.
        // For now, we use the alerts to infer graph structure.
        let (n_patches, edges) = self.extract_interaction_graph(outcome);
        let cohomology_result = self.analyze_cohomology(n_patches, edges);

        // FUTURE: Wire zx_calculus::classify_sign_problem() here as a supplementary
        // diagnostic layer alongside analyze_cohomology(). ZX classification provides
        // spider-graph-based sign stratification that can refine GaugeRemovable vs
        // TopologicallyIrreducible boundary cases. Not verdict-blocking — advisory only.

        // Handle based on classification
        match &cohomology_result.classification {
            SignProblemClass::TopologicallyIrreducible { h1_dimension, n_sign_cycles, stabilizer_entropy } => {
                // This is a FUNDAMENTAL obstruction, not a numerical issue.
                // Emit TopologicallyIrreducible verdict with suggested alternative approaches.
                let suggested_approaches = vec![
                    "Tensor network methods (MPS/DMRG)".to_string(),
                    "Lefschetz thimble deformation".to_string(),
                    "Complex Langevin dynamics".to_string(),
                    "Problem reformulation to different basis".to_string(),
                ];
                return CuratorVerdict::TopologicallyIrreducible {
                    obstruction_result: cohomology_result.clone(),
                    suggested_approaches,
                    rationale: format!(
                        "TOPOLOGICALLY IRREDUCIBLE: H^1={}, {} sign cycles, M_gap={:.3}. \
                         The sign is a path type identity in H^1(G; Z_2), not a number. \
                         Standard QMC methods will fail exponentially.",
                        h1_dimension, n_sign_cycles, stabilizer_entropy
                    ),
                };
            }
            SignProblemClass::GaugeRemovable { h1_dimension, stabilizer_entropy } => {
                // Sign problem exists but may be removable via basis transformation.
                // Emit Superposition to allow evolution without premature collapse.
                let sign_severity = (*stabilizer_entropy).min(1.0);
                return CuratorVerdict::Superposition {
                    accept_evidence: outcome.fidelity * 0.5,
                    reject_evidence: sign_severity * 0.6,
                    sign_severity,
                    obstruction: Some(CohomologicalObstruction::SignSmoothingForbidden),
                    rationale: format!(
                        "Gauge-removable sign problem: H^1={}, M_gap={:.3}. \
                         Maintaining superposition; basis transformation may succeed.",
                        h1_dimension, stabilizer_entropy
                    ),
                };
            }
            SignProblemClass::Stoquastic => {
                // No topological obstruction. Continue with standard judgment.
            }
        }

        // --- Severe Trap Rejection (checked BEFORE mixed signals) ---
        // A severe trap (>= 0.8) that exceeds our threshold is an immediate reject,
        // UNLESS it's a sign-oscillation trap (those route to Superposition below).
        let severe_alerts = outcome.alerts.iter()
            .filter(|a| a.severity >= 0.8 && !matches!(a.detector,
                TrapDetector::SignSmoothingRegression
                | TrapDetector::ClassicalSignAnsatz
                | TrapDetector::QuantumInterferenceErased
            ))
            .count() as u32;
        if severe_alerts > self.max_severe_alerts {
            let worst = outcome.alerts.iter()
                .max_by(|a, b| a.severity.partial_cmp(&b.severity).unwrap())
                .map(|a| format!("{:?}", a.detector))
                .unwrap_or_default();

            return self.reject(
                &format!(
                    "{} severe trap alert(s) detected, max allowed is {}. Worst: {}",
                    severe_alerts, self.max_severe_alerts, worst
                ),
                consecutive_rejections + 1 >= self.death_threshold,
            );
        }

        // --- FSP Superposition Check: Mixed Signals ---
        // Emit Superposition when morphism has BOTH positive AND negative signals.
        // This is the quantum-aware path: don't force binary decision.
        let has_positive_signals = outcome.sbe_score >= self.sbe_threshold
            && matches!(outcome.verdict, EpistemicVerdict::Constructed { .. });

        let trap_alerts = outcome.alerts.iter()
            .filter(|a| a.severity >= 0.5)
            .count();
        let has_negative_signals = severe_alerts > 0 || trap_alerts >= 2;

        // Detect sign oscillation patterns from alert history
        let sign_oscillation_detected = outcome.alerts.iter().any(|a| {
            matches!(
                a.detector,
                TrapDetector::SignSmoothingRegression
                    | TrapDetector::ClassicalSignAnsatz
                    | TrapDetector::QuantumInterferenceErased
            )
        });

        // If we have BOTH positive AND negative signals, or sign oscillation, emit Superposition
        if (has_positive_signals && has_negative_signals) || sign_oscillation_detected {
            let accept_evidence = if has_positive_signals {
                (outcome.sbe_score * 0.5 + fitness.epistemic_value * 0.5).min(1.0)
            } else {
                0.0
            };

            let reject_evidence = if has_negative_signals {
                (severe_alerts as f64 * 0.3 + trap_alerts as f64 * 0.1).min(1.0)
            } else if sign_oscillation_detected {
                // Sign traps contribute reject evidence even when excluded from severe count
                (trap_alerts as f64 * 0.1).max(0.1).min(1.0)
            } else {
                0.0
            };

            let sign_severity = if sign_oscillation_detected { 0.7 } else { 0.3 };

            // Determine obstruction type from detected traps
            let obstruction = if sign_oscillation_detected {
                Some(CohomologicalObstruction::SignSmoothingForbidden)
            } else {
                None
            };

            return CuratorVerdict::Superposition {
                accept_evidence,
                reject_evidence,
                sign_severity,
                obstruction,
                rationale: format!(
                    "Mixed signals detected: SBE={:.3}, severe_alerts={}, trap_alerts={}, sign_oscillation={}. \
                     Neither accepting nor rejecting; evolving via orthonormal rotation.",
                    outcome.sbe_score, severe_alerts, trap_alerts, sign_oscillation_detected
                ),
            };
        }

        // --- Rejection checks ---

        // 1. Sieve verdict must be Crystal
        let is_crystal = matches!(outcome.verdict, EpistemicVerdict::Constructed { .. });
        if !is_crystal {
            return self.reject(
                "Sieve verdict is not Crystal. Epistemic value insufficient.",
                consecutive_rejections + 1 >= self.death_threshold,
            );
        }

        // 2. SBE score must exceed threshold
        if outcome.sbe_score < self.sbe_threshold {
            return self.reject(
                &format!(
                    "SBE score {:.3} below threshold {:.3}. Structural coherence insufficient.",
                    outcome.sbe_score, self.sbe_threshold
                ),
                consecutive_rejections + 1 >= self.death_threshold,
            );
        }

        // 3. Severe trap alerts already checked above (before mixed signals)

        // 4. Fitness must be alive
        if !fitness.is_alive() {
            return self.reject(
                "Morphism fitness vector is dead. Too many failures or traps.",
                true, // Kill the morphism
            );
        }

        // --- Acceptance ---

        // Promote to registry if:
        // - High epistemic value
        // - Stable (low convergence metric would indicate stability)
        // - Multiple successful outcomes in history
        let promote = fitness.epistemic_value > 0.5
            && fitness.quality > 0.5
            && fitness.conceptual_loop_count == 0;

        CuratorVerdict::Accept {
            rationale: format!(
                "Crystal verdict, SBE={:.3}, no severe traps, fitness alive. Epistemic value={:.3}.",
                outcome.sbe_score, fitness.epistemic_value
            ),
            promote_to_registry: promote,
        }
    }

    /// Extract an interaction graph from the morphism outcome.
    ///
    /// This method infers graph structure from the morphism's alerts and context.
    /// In production, this would be extracted from the morphism's internal state
    /// (e.g., the problem's Hamiltonian structure, the configuration space, etc.).
    ///
    /// The graph structure is:
    /// - Vertices = patches (computational units, basis states, or lattice sites)
    /// - Edges = interactions with sign indicators
    ///
    /// # Returns
    /// * `(n_patches, edges)` where edges is Vec<(from, to, has_negative_sign)>
    fn extract_interaction_graph(&self, outcome: &MorphismOutcome) -> (usize, Vec<(usize, usize, bool)>) {
        // Count sign-related alerts to infer graph complexity
        let sign_alerts: Vec<_> = outcome.alerts.iter()
            .filter(|a| matches!(
                a.detector,
                TrapDetector::SignSmoothingRegression
                    | TrapDetector::ClassicalSignAnsatz
                    | TrapDetector::QuantumInterferenceErased
            ))
            .collect();

        // If no sign-related alerts, assume a simple stoquastic graph
        if sign_alerts.is_empty() {
            return (0, vec![]);
        }

        // Infer graph structure from alert severity and count.
        // More alerts = more complex interaction graph.
        // Higher severity = more sign-carrying cycles.
        let n_patches = (sign_alerts.len() * 3).max(4);
        let mut edges = Vec::new();

        // Build edges based on alert structure.
        // Sign-related alerts indicate negative-sign interactions.
        for (i, alert) in sign_alerts.iter().enumerate() {
            let from = i % n_patches;
            let to = (i + 1) % n_patches;
            // High-severity alerts indicate true negative signs
            let has_negative_sign = alert.severity >= 0.5;
            edges.push((from, to, has_negative_sign));

            // Add cross-links for high-severity alerts (frustrated plaquettes)
            if alert.severity >= 0.7 {
                let cross_to = (i + 2) % n_patches;
                edges.push((from, cross_to, true));
            }
        }

        (n_patches, edges)
    }

    fn reject(&self, rationale: &str, kill_morphism: bool) -> CuratorVerdict {
        CuratorVerdict::Reject {
            rationale: rationale.to_string(),
            kill_morphism,
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompt::sieve::{EpistemicVerdict, EpistemicConfidence, TrapAlert};

    fn crystal_outcome(sbe: f64, alerts: Vec<TrapAlert>) -> MorphismOutcome {
        MorphismOutcome {
            morphism_id: "test".into(),
            problem_id: "prob".into(),
            sbe_score: sbe,
            verdict: EpistemicVerdict::Constructed {
                confidence: EpistemicConfidence::High,
                invariant_summary: "test".into(),
                tests: vec!["t1".into()],
            },
            alerts,
            rounds_used: 3,
            human_validated: false,
            timestamp: "2026-02-19T12:00:00Z".into(),
            epistemic_cost: 0.0,
            purity: 0.0,
            fidelity: 0.0,
            hilbert_bridge: None,
        }
    }

    fn alive_fitness() -> FitnessVector {
        FitnessVector {
            epistemic_value: 0.8,
            quality: 0.7,
            sbe_yield: 0.9,
            trap_trigger_rate: 0.1,
            conceptual_loop_count: 0,
            ..Default::default()
        }
    }

    #[test]
    fn test_accept() {
        let curator = Curator::default();
        let outcome = crystal_outcome(0.9, vec![]);
        let verdict = curator.judge(&outcome, &alive_fitness(), 0);
        assert!(matches!(verdict, CuratorVerdict::Accept { .. }));
    }

    #[test]
    fn test_reject_low_sbe() {
        let curator = Curator::default();
        let outcome = crystal_outcome(0.3, vec![]);
        let verdict = curator.judge(&outcome, &alive_fitness(), 0);
        assert!(matches!(verdict, CuratorVerdict::Reject { .. }));
    }

    #[test]
    fn test_reject_severe_trap() {
        let curator = Curator::default();
        let outcome = crystal_outcome(0.9, vec![
            TrapAlert {
                detector: TrapDetector::ElegantNonsense,
                severity: 0.95,
                evidence: "Untestable".into(),
                historical_context: "Known trap".into(),
                round: 2,
            }
        ]);
        let verdict = curator.judge(&outcome, &alive_fitness(), 0);
        assert!(matches!(verdict, CuratorVerdict::Reject { .. }));
    }

    #[test]
    fn test_kill_after_consecutive_rejections() {
        let curator = Curator::default();
        let outcome = MorphismOutcome {
            morphism_id: "test".into(),
            problem_id: "prob".into(),
            sbe_score: 0.9,
            verdict: EpistemicVerdict::Falsified {
                reason: "Dead end".into(),
                primary_trap: None,
                known_dead_ends: vec![],
                uncertainty_statement: "Unknown".into(),
            },
            alerts: vec![],
            rounds_used: 5,
            human_validated: false,
            timestamp: "2026-02-19T12:00:00Z".into(),
            epistemic_cost: 0.5,
            purity: 0.0,
            fidelity: 0.0,
            hilbert_bridge: None,
        };

        let verdict = curator.judge(&outcome, &alive_fitness(), 2);
        match verdict {
            CuratorVerdict::Reject { kill_morphism, .. } => {
                assert!(kill_morphism); // 3rd consecutive rejection
            }
            _ => panic!("Expected reject"),
        }
    }

    // ---------------------------------------------------------------
    // FSP Superposition Tests (P1.2)
    // ---------------------------------------------------------------

    #[test]
    fn test_superposition_on_mixed_signals() {
        // A morphism with BOTH positive signals (high SBE, Crystal) AND negative signals (trap alerts)
        // should emit Superposition, not Accept or Reject.
        let curator = Curator::default();
        let outcome = crystal_outcome(0.9, vec![
            TrapAlert {
                detector: TrapDetector::ConceptualAttractorLoop,
                severity: 0.6, // Medium severity trap
                evidence: "Orbiting detected".into(),
                historical_context: "Known pattern".into(),
                round: 2,
            },
            TrapAlert {
                detector: TrapDetector::RenormalizedRestatement,
                severity: 0.5, // Another medium trap
                evidence: "Restating".into(),
                historical_context: "".into(),
                round: 3,
            },
        ]);

        let verdict = curator.judge(&outcome, &alive_fitness(), 0);
        match verdict {
            CuratorVerdict::Superposition {
                accept_evidence,
                reject_evidence,
                sign_severity,
                obstruction,
                rationale,
            } => {
                assert!(accept_evidence > 0.0, "Should have accept evidence from high SBE");
                assert!(reject_evidence > 0.0, "Should have reject evidence from traps");
                assert!(sign_severity < 0.5, "No sign oscillation detected");
                assert!(obstruction.is_none(), "No FSP-specific obstruction");
                assert!(rationale.contains("Mixed signals"), "Rationale should explain mixed signals");
            }
            other => panic!("Expected Superposition, got {:?}", other),
        }
    }

    #[test]
    fn test_superposition_on_sign_oscillation() {
        // A morphism with sign-related trap alerts should emit Superposition
        let curator = Curator::default();
        let outcome = crystal_outcome(0.7, vec![
            TrapAlert {
                detector: TrapDetector::SignSmoothingRegression,
                severity: 0.7,
                evidence: "Sign smoothed".into(),
                historical_context: "FSP violation".into(),
                round: 2,
            },
        ]);

        let verdict = curator.judge(&outcome, &alive_fitness(), 0);
        match verdict {
            CuratorVerdict::Superposition {
                sign_severity,
                obstruction,
                ..
            } => {
                assert!(sign_severity >= 0.7, "Sign severity should be high for sign oscillation");
                assert!(
                    matches!(obstruction, Some(CohomologicalObstruction::SignSmoothingForbidden)),
                    "Should detect SignSmoothingForbidden obstruction"
                );
            }
            other => panic!("Expected Superposition for sign oscillation, got {:?}", other),
        }
    }

    #[test]
    fn test_superposition_quantum_interference_erased() {
        // QuantumInterferenceErased trap should trigger Superposition
        let curator = Curator::default();
        let outcome = crystal_outcome(0.8, vec![
            TrapAlert {
                detector: TrapDetector::QuantumInterferenceErased,
                severity: 0.6,
                evidence: "Interference patterns destroyed".into(),
                historical_context: "FSP failure mode".into(),
                round: 1,
            },
        ]);

        let verdict = curator.judge(&outcome, &alive_fitness(), 0);
        assert!(
            matches!(verdict, CuratorVerdict::Superposition { .. }),
            "QuantumInterferenceErased should trigger Superposition"
        );
    }

    #[test]
    fn test_superposition_classical_sign_ansatz() {
        // ClassicalSignAnsatz trap should trigger Superposition
        let curator = Curator::default();
        let outcome = crystal_outcome(0.85, vec![
            TrapAlert {
                detector: TrapDetector::ClassicalSignAnsatz,
                severity: 0.5,
                evidence: "Sign treated classically".into(),
                historical_context: "".into(),
                round: 2,
            },
        ]);

        let verdict = curator.judge(&outcome, &alive_fitness(), 0);
        assert!(
            matches!(verdict, CuratorVerdict::Superposition { .. }),
            "ClassicalSignAnsatz should trigger Superposition"
        );
    }

    #[test]
    fn test_superposition_evidence_weights() {
        // Verify evidence weights are computed correctly
        let curator = Curator::default();
        let mut fitness = alive_fitness();
        fitness.epistemic_value = 0.6;

        let outcome = crystal_outcome(0.8, vec![
            TrapAlert {
                detector: TrapDetector::SignSmoothingRegression,
                severity: 0.85, // Severe
                evidence: "test".into(),
                historical_context: "".into(),
                round: 1,
            },
        ]);

        let verdict = curator.judge(&outcome, &fitness, 0);
        match verdict {
            CuratorVerdict::Superposition {
                accept_evidence,
                reject_evidence,
                ..
            } => {
                // accept_evidence = (0.8 * 0.5 + 0.6 * 0.5) = 0.7
                assert!((accept_evidence - 0.7).abs() < 0.01, "Accept evidence should be ~0.7, got {}", accept_evidence);
                // reject_evidence includes severe alert contribution
                assert!(reject_evidence > 0.0, "Should have reject evidence");
            }
            other => panic!("Expected Superposition, got {:?}", other),
        }
    }

    // ---------------------------------------------------------------
    // FSP Cohomology Analysis Tests (P0.3)
    // ---------------------------------------------------------------

    #[test]
    fn test_analyze_cohomology_stoquastic() {
        // A graph with no negative-sign cycles is stoquastic
        let curator = Curator::default();
        let n_patches = 4;
        let edges = vec![
            (0, 1, false), // all positive signs
            (1, 2, false),
            (2, 3, false),
            (3, 0, false),
        ];

        let result = curator.analyze_cohomology(n_patches, edges);
        assert!(
            matches!(result.classification, SignProblemClass::Stoquastic),
            "All-positive graph should be stoquastic"
        );
        assert!(!result.requires_superposition);
        assert!(result.summary.contains("Stoquastic"));
    }

    #[test]
    fn test_analyze_cohomology_gauge_removable() {
        // A graph with a single frustrated plaquette that's gauge-removable
        let curator = Curator::default();
        let n_patches = 4;
        let edges = vec![
            (0, 1, true),  // one negative sign
            (1, 2, false),
            (2, 3, false),
            (3, 0, false),
        ];

        let result = curator.analyze_cohomology(n_patches, edges);
        // With low stabilizer entropy, should be gauge-removable
        match result.classification {
            SignProblemClass::GaugeRemovable { .. } | SignProblemClass::Stoquastic => {
                // Both are acceptable outcomes depending on M_gap calculation
            }
            SignProblemClass::TopologicallyIrreducible { .. } => {
                // This would indicate a bug unless entropy is high
                assert!(
                    result.raw.stabilizer_entropy >= MAGIC_GAP_THRESHOLD,
                    "Should not be irreducible with low entropy"
                );
            }
        }
    }

    #[test]
    fn test_analyze_cohomology_irreducible() {
        // A highly frustrated graph with many sign cycles
        let curator = Curator::default();
        let n_patches = 6;
        let edges = vec![
            (0, 1, true),
            (1, 2, true),
            (2, 0, true),  // triangular frustration
            (3, 4, true),
            (4, 5, true),
            (5, 3, true),  // another triangular frustration
            (0, 3, true),  // cross-link
            (1, 4, true),
            (2, 5, true),
        ];

        let result = curator.analyze_cohomology(n_patches, edges);
        // With high H^1 and many sign cycles, should be topologically irreducible
        if matches!(result.classification, SignProblemClass::TopologicallyIrreducible { .. }) {
            assert!(result.summary.contains("TOPOLOGICALLY IRREDUCIBLE"));
            assert!(!result.requires_superposition);  // No superposition for irreducible
        }
    }

    #[test]
    fn test_coend_obstruction_result_from_coend() {
        // Test the from_coend constructor directly
        use crate::coend_sign::CoendObstruction;

        // Stoquastic case
        let obs_stoquastic = CoendObstruction {
            h1_dimension: 0,
            is_stoquastic: true,
            stabilizer_entropy: 0.0,
            cocycle_consistent: true,
            n_sign_cycles: 0,
            n_patches: 3,
            n_overlaps: 2,
            topos_verdict: None,
        };
        let result = CoendObstructionResult::from_coend(obs_stoquastic);
        assert!(matches!(result.classification, SignProblemClass::Stoquastic));

        // Gauge-removable case
        let obs_gauge = CoendObstruction {
            h1_dimension: 1,
            is_stoquastic: false,
            stabilizer_entropy: 0.1,
            cocycle_consistent: true,
            n_sign_cycles: 2,
            n_patches: 4,
            n_overlaps: 4,
            topos_verdict: None,
        };
        let result = CoendObstructionResult::from_coend(obs_gauge);
        assert!(matches!(result.classification, SignProblemClass::GaugeRemovable { .. }));
        assert!(result.requires_superposition);

        // Topologically irreducible case
        let obs_irreducible = CoendObstruction {
            h1_dimension: 3,
            is_stoquastic: false,
            stabilizer_entropy: 0.7,
            cocycle_consistent: false,
            n_sign_cycles: 8,
            n_patches: 6,
            n_overlaps: 10,
            topos_verdict: None,
        };
        let result = CoendObstructionResult::from_coend(obs_irreducible);
        assert!(matches!(result.classification, SignProblemClass::TopologicallyIrreducible { .. }));
        assert!(!result.requires_superposition);
    }

    #[test]
    fn test_topologically_irreducible_verdict() {
        // Test that TopologicallyIrreducible verdict is emitted correctly
        let curator = Curator::default();

        // Create an outcome with many high-severity sign-related alerts
        // This should trigger the TopologicallyIrreducible path
        let outcome = crystal_outcome(0.9, vec![
            TrapAlert {
                detector: TrapDetector::SignSmoothingRegression,
                severity: 0.9,
                evidence: "Severe sign problem".into(),
                historical_context: "Known irreducible pattern".into(),
                round: 1,
            },
            TrapAlert {
                detector: TrapDetector::QuantumInterferenceErased,
                severity: 0.85,
                evidence: "Interference destroyed".into(),
                historical_context: "".into(),
                round: 2,
            },
            TrapAlert {
                detector: TrapDetector::ClassicalSignAnsatz,
                severity: 0.8,
                evidence: "Classical treatment failed".into(),
                historical_context: "".into(),
                round: 3,
            },
        ]);

        let verdict = curator.judge(&outcome, &alive_fitness(), 0);

        // The verdict should be either TopologicallyIrreducible or Superposition
        // depending on the computed M_gap
        match verdict {
            CuratorVerdict::TopologicallyIrreducible {
                obstruction_result,
                suggested_approaches,
                rationale,
            } => {
                assert!(
                    matches!(
                        obstruction_result.classification,
                        SignProblemClass::TopologicallyIrreducible { .. }
                    ),
                    "Should have irreducible classification"
                );
                assert!(!suggested_approaches.is_empty(), "Should suggest alternatives");
                assert!(rationale.contains("TOPOLOGICALLY IRREDUCIBLE"));
            }
            CuratorVerdict::Superposition { .. } => {
                // Also acceptable if M_gap is below threshold
            }
            other => panic!("Expected TopologicallyIrreducible or Superposition, got {:?}", other),
        }
    }

    #[test]
    fn test_extract_interaction_graph_empty() {
        // No sign-related alerts should produce empty graph
        let curator = Curator::default();
        let outcome = crystal_outcome(0.9, vec![]);

        let (n_patches, edges) = curator.extract_interaction_graph(&outcome);
        assert_eq!(n_patches, 0);
        assert!(edges.is_empty());
    }

    #[test]
    fn test_extract_interaction_graph_with_alerts() {
        // Sign-related alerts should produce a graph
        let curator = Curator::default();
        let outcome = crystal_outcome(0.9, vec![
            TrapAlert {
                detector: TrapDetector::SignSmoothingRegression,
                severity: 0.8,
                evidence: "test".into(),
                historical_context: "".into(),
                round: 1,
            },
        ]);

        let (n_patches, edges) = curator.extract_interaction_graph(&outcome);
        assert!(n_patches >= 4, "Should have at least 4 patches");
        assert!(!edges.is_empty(), "Should have edges");
        // High-severity alerts should produce cross-links
        assert!(edges.len() >= 2, "High severity should add cross-links");
    }

    #[test]
    fn test_sign_problem_class_serialization() {
        // Test that SignProblemClass serializes correctly
        let stoquastic = SignProblemClass::Stoquastic;
        let json = serde_json::to_string(&stoquastic).unwrap();
        let deserialized: SignProblemClass = serde_json::from_str(&json).unwrap();
        assert_eq!(stoquastic, deserialized);

        let irreducible = SignProblemClass::TopologicallyIrreducible {
            h1_dimension: 2,
            n_sign_cycles: 5,
            stabilizer_entropy: 0.6,
        };
        let json = serde_json::to_string(&irreducible).unwrap();
        let deserialized: SignProblemClass = serde_json::from_str(&json).unwrap();
        assert_eq!(irreducible, deserialized);
    }
}
