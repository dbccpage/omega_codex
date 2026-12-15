// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__epistemic_immune.rs bytes=14628 sha256=ea2c3f883148a6e12885d0c6fd091e9fb90071c7c5fb117b5af2252f66298457
//! --- yaml
//! title: epistemic_immune
//! file_name: epistemic_immune.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/epistemic_immune.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Autopoietic Cohomology
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent.lambdas.l108.epistemic_immune
//! description: >
//!   Antibiotic Loop — the runtime immune system that reads
//!   historical failure data from the Unified Global Trace (UGT) and injects
//!   it into the EpistemicSieve constraints when incoming prompt geometry
//!   shows high entropy. This creates a closed feedback loop:
//!
//! ```text
//!     perception -> entropy check -> historical poison injection -> codegen
//! ```
//!
//!   The system recursively develops antibodies against known failure patterns,
//!   becoming more resistant to previously-seen epistemic hallucinations.
//! ---

use std::io::BufRead;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::omega_engine::omega_engine_sieve::{EpistemicSieve, TrapDetector};
use crate::omega_engine::omega_engine_trace::{
    EpistemicTrace, FailurePattern, PromptGeometrySnapshot,
};

// ---------------------------------------------------------------------------
// 1. AntibioticMemory — the accumulated immune state
// ---------------------------------------------------------------------------

/// Accumulated epistemic antibodies extracted from historical traces.
///
/// This is the "immune memory" of the system. It stores:
///   - `poison_phrases`: known hallucination fragments that recur across failed morphisms
///   - `failure_patterns`: TrapDetector types that fired historically
///   - `entropy_threshold`: geometry entropy above which injection activates
///
/// The memory is populated from the Unified Global Trace (UGT) JSONL file,
/// which is the forensic record of all past morphism executions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntibioticMemory {
    /// Known poison phrases extracted from historical traces.
    /// These are the "antigens" — specific text patterns that indicate
    /// hallucination pathology.
    pub poison_phrases: Vec<String>,
    /// Historical failure patterns (TrapDetector types) that have fired.
    pub failure_patterns: Vec<FailurePattern>,
    /// Entropy threshold above which antibiotic injection activates.
    /// Default: 0.7 (high entropy = high uncertainty = high risk).
    pub entropy_threshold: f64,
    /// Number of traces ingested.
    pub traces_ingested: usize,
}

impl Default for AntibioticMemory {
    fn default() -> Self {
        Self {
            poison_phrases: Vec::new(),
            failure_patterns: Vec::new(),
            entropy_threshold: 0.7,
            traces_ingested: 0,
        }
    }
}

impl AntibioticMemory {
    /// Create a new empty antibiotic memory with the given entropy threshold.
    pub fn new(entropy_threshold: f64) -> Self {
        Self {
            entropy_threshold,
            ..Default::default()
        }
    }

    /// Read the Unified Global Trace JSONL file and extract antibiotic data.
    ///
    /// Each line of the file is a JSON-serialized `EpistemicTrace`. We extract:
    ///   - `poison_phrases` from traces where failure_patterns were triggered
    ///   - `failure_patterns` (the TrapDetector types that fired)
    ///
    /// Lines that fail to parse are silently skipped (forensic data may be
    /// partially corrupted and we prefer resilience over strictness).
    pub fn from_ugt_file(path: &Path) -> Result<Self, std::io::Error> {
        let file = std::fs::File::open(path)?;
        let reader = std::io::BufReader::new(file);

        reader
            .lines()
            .try_fold(Self::default(), |mut memory, line| {
                let line = line?;
                if let Some(trace) = (!line.trim().is_empty())
                    .then(|| serde_json::from_str::<EpistemicTrace>(&line).ok())
                    .flatten()
                {
                    memory.ingest_trace(&trace);
                }
                // Silently skip blank/unparseable lines — forensic resilience
                Ok(memory)
            })
    }

    /// Ingest a single epistemic trace into the antibiotic memory.
    ///
    /// Extraction rules:
    ///   - Only ingest poison_phrases from traces that have failure_patterns
    ///     (i.e., the phrase is associated with actual detected pathology)
    ///   - Deduplicate by checking for membership before inserting
    pub fn ingest_trace(&mut self, trace: &EpistemicTrace) {
        self.traces_ingested += 1;

        // Extract failure patterns — deduplicated via iterator chain
        let new_patterns: Vec<_> = trace
            .failure_patterns
            .iter()
            .filter(|p| !self.failure_patterns.contains(p))
            .cloned()
            .collect();
        self.failure_patterns.extend(new_patterns);

        // Only extract poison phrases from traces that show pathology
        // Deduplicate via case-insensitive comparison, skip empty after trim
        if !trace.failure_patterns.is_empty() {
            let new_phrases: Vec<_> = trace
                .poison_phrases
                .iter()
                .filter(|phrase| {
                    let normalized = phrase.trim().to_lowercase();
                    !normalized.is_empty()
                        && !self
                            .poison_phrases
                            .iter()
                            .any(|p| p.to_lowercase() == normalized)
                })
                .cloned()
                .collect();
            self.poison_phrases.extend(new_phrases);
        }
    }

    /// Check whether the incoming perception geometry has high enough entropy
    /// to warrant antibiotic injection.
    ///
    /// High entropy = high uncertainty = the system is likely to hallucinate
    /// = historical antibodies should be activated.
    pub fn should_inject(&self, geometry: &PromptGeometrySnapshot) -> bool {
        geometry.entropy > self.entropy_threshold && !self.poison_phrases.is_empty()
    }

    /// Inject historical antibodies into the EpistemicSieve's constraints.
    ///
    /// This is the autopoietic loop closure:
    ///   1. Past traces recorded `poison_phrases` associated with failures
    ///   2. This method reads them from memory
    ///   3. When entropy > threshold, it injects them as `mandatory_outputs`
    ///      (structural constraints) into the sieve BEFORE codegen begins
    ///
    /// The effect: the Woland arms itself with knowledge of past failures,
    /// making it harder for the same pathological patterns to recur.
    pub fn inject_into_sieve(&self, sieve: &mut EpistemicSieve) {
        use crate::omega_engine::omega_engine_trace::AntiMorphismConstraint;

        // 1. Add poison phrases as forbidden patterns to all existing constraints
        //    Flattened from nested for-loops into iter_mut + extend chain.
        sieve.constraints.iter_mut().for_each(|constraint| {
            let new_avoidances: Vec<_> = self
                .poison_phrases
                .iter()
                .map(|phrase| format!("AVOID: {}", phrase))
                .filter(|avoidance| !constraint.mandatory_outputs.contains(avoidance))
                .collect();
            constraint.mandatory_outputs.extend(new_avoidances);
        });

        // 2. If no constraints exist yet, create a prophylactic one
        if sieve.constraints.is_empty() && !self.poison_phrases.is_empty() {
            // Build a prophylactic constraint from historical antibodies
            let signature = crate::omega_engine::omega_engine_trace::TrapSignature {
                dominant_trap: self
                    .failure_patterns
                    .first()
                    .cloned()
                    .unwrap_or(TrapDetector::ConceptualAttractorLoop),
                frequency: 1.0,
                average_round_of_failure: 2.0,
                lineage_span: self.traces_ingested,
                cost_burden: 0.0,
                detector_profile: self.failure_patterns.clone(),
                evidence_samples: self.poison_phrases.iter().take(3).cloned().collect(),
            };

            let mut constraint = AntiMorphismConstraint::synthesize(&signature);

            // Inject poison phrases as mandatory avoidance — iterator map chain
            constraint.mandatory_outputs.extend(
                self.poison_phrases
                    .iter()
                    .map(|phrase| format!("AVOID: {}", phrase)),
            );

            // Activate all historical detectors
            constraint.additional_detectors = self.failure_patterns.clone();

            sieve.constraints.push(constraint);
        }

        // 3. Activate all historical failure pattern detectors in the sieve
        //    Deduplicated via filter + extend chain.
        let new_detectors: Vec<_> = self
            .failure_patterns
            .iter()
            .filter(|p| !sieve.trap_detectors.contains(p))
            .cloned()
            .collect();
        sieve.trap_detectors.extend(new_detectors);
    }
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn mock_geometry(entropy: f64) -> PromptGeometrySnapshot {
        PromptGeometrySnapshot {
            morphism_type: "test".into(),
            prompt_class: "test".into(),
            entropy,
            coherence: 0.5,
            decidability: 0.5,
            cost: 0.1,
            novelty: 0.3,
            intent_clarity: 0.8,
            hostility: 0.0,
        }
    }

    #[test]
    fn test_empty_memory_does_not_inject() {
        let memory = AntibioticMemory::default();
        let geo = mock_geometry(0.9);
        assert!(!memory.should_inject(&geo));
    }

    #[test]
    fn test_low_entropy_does_not_inject() {
        let mut memory = AntibioticMemory::default();
        memory.poison_phrases.push("hallucinated garbage".into());
        let geo = mock_geometry(0.3);
        assert!(!memory.should_inject(&geo));
    }

    #[test]
    fn test_high_entropy_with_antibodies_injects() {
        let mut memory = AntibioticMemory::default();
        memory.poison_phrases.push("hallucinated garbage".into());
        let geo = mock_geometry(0.9);
        assert!(memory.should_inject(&geo));
    }

    #[test]
    fn test_ingest_deduplicates_phrases() {
        let mut memory = AntibioticMemory::default();

        let trace1 = mock_trace(
            vec!["bad phrase".into()],
            vec![TrapDetector::ElegantNonsense],
        );
        let trace2 = mock_trace(
            vec!["Bad Phrase".into(), "new phrase".into()],
            vec![TrapDetector::ElegantNonsense],
        );

        memory.ingest_trace(&trace1);
        memory.ingest_trace(&trace2);

        assert_eq!(memory.poison_phrases.len(), 2); // "bad phrase" + "new phrase"
        assert_eq!(memory.traces_ingested, 2);
    }

    #[test]
    fn test_no_poison_from_clean_trace() {
        let mut memory = AntibioticMemory::default();

        // Trace with poison phrases but NO failure patterns -> should not ingest phrases
        let trace = mock_trace(
            vec!["suspicious phrase".into()],
            vec![], // No failures
        );
        memory.ingest_trace(&trace);

        assert!(memory.poison_phrases.is_empty());
        assert_eq!(memory.traces_ingested, 1);
    }

    #[test]
    fn test_inject_creates_prophylactic_constraint() {
        let mut memory = AntibioticMemory::default();
        memory.poison_phrases.push("fixednode".into());
        memory
            .failure_patterns
            .push(TrapDetector::FixedNodeApproximation);

        let domain = crate::omega_engine::omega_engine_physics::PhysicsDomain::Unknown;
        let mut sieve = EpistemicSieve::new(&domain);
        assert!(sieve.constraints.is_empty());

        memory.inject_into_sieve(&mut sieve);

        assert_eq!(sieve.constraints.len(), 1);
        assert!(sieve.constraints[0]
            .mandatory_outputs
            .iter()
            .any(|o| o.contains("fixednode")));
    }

    fn mock_trace(
        poison_phrases: Vec<String>,
        failure_patterns: Vec<FailurePattern>,
    ) -> EpistemicTrace {
        use crate::omega_engine::omega_engine_genealogy::MorphismOutcome;
        use crate::omega_engine::omega_engine_sieve::EpistemicVerdict;
        use crate::omega_engine::omega_engine_trace::CategoricalSignatureSnapshot;

        EpistemicTrace {
            morphism_id: "test_morph".into(),
            problem_id: "test_prob".into(),
            generation: 1,
            timestamp: "2026-01-01T00:00:00Z".into(),
            geometry: mock_geometry(0.5),
            signature: CategoricalSignatureSnapshot {
                domain: "test".into(),
                operation: "test".into(),
                tier: 1,
                enrichment: None,
            },
            outcome: MorphismOutcome {
                morphism_id: "test_morph".into(),
                problem_id: "test_prob".into(),
                geometry_vector: None,
                sbe_score: 0.0,
                verdict: EpistemicVerdict::Falsified {
                    reason: "test".into(),
                    primary_trap: None,
                    known_dead_ends: Vec::new(),
                    uncertainty_statement: "test".into(),
                },
                alerts: Vec::new(),
                rounds_used: 1,
                human_validated: false,
                timestamp: "2026-01-01T00:00:00Z".into(),
                epistemic_cost: 0.0,
                purity: 0.0,
                fidelity: 0.0,
                hilbert_bridge: None,
            },
            cognitive_state: None,
            canonical_content: None,
            rounds: Vec::new(),
            raw_phases: Vec::new(),
            ensemble_dynamics: None,
            failure_patterns,
            poison_phrases,
            abstraction_drift_score: 0.0,
            semantic_fingerprint: None,
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__epistemic_immune.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__epistemic_immune.rs bytes=9676 sha256=22aa9d3be88e85f75cff00dd08161e66c7195b2d8ad843649f80fda569854dc9

use std::io::BufRead;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::omega_engine::omega_engine_sieve::{EpistemicSieve, TrapDetector};
use crate::omega_engine::omega_engine_trace::{
    EpistemicTrace, FailurePattern, PromptGeometrySnapshot,
};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntibioticMemory {
    pub poison_phrases: Vec<String>,
    pub failure_patterns: Vec<FailurePattern>,
    pub entropy_threshold: f64,
    pub traces_ingested: usize,
}

impl Default for AntibioticMemory {
    fn default() -> Self {
        Self {
            poison_phrases: Vec::new(),
            failure_patterns: Vec::new(),
            entropy_threshold: 0.7,
            traces_ingested: 0,
        }
    }
}

impl AntibioticMemory {
    pub fn new(entropy_threshold: f64) -> Self {
        Self {
            entropy_threshold,
            ..Default::default()
        }
    }

    pub fn from_ugt_file(path: &Path) -> Result<Self, std::io::Error> {
        let file = std::fs::File::open(path)?;
        let reader = std::io::BufReader::new(file);

        reader
            .lines()
            .try_fold(Self::default(), |mut memory, line| {
                let line = line?;
                if let Some(trace) = (!line.trim().is_empty())
                    .then(|| serde_json::from_str::<EpistemicTrace>(&line).ok())
                    .flatten()
                {
                    memory.ingest_trace(&trace);
                }
                Ok(memory)
            })
    }

    pub fn ingest_trace(&mut self, trace: &EpistemicTrace) {
        self.traces_ingested += 1;

        let new_patterns: Vec<_> = trace
            .failure_patterns
            .iter()
            .filter(|p| !self.failure_patterns.contains(p))
            .cloned()
            .collect();
        self.failure_patterns.extend(new_patterns);

        if !trace.failure_patterns.is_empty() {
            let new_phrases: Vec<_> = trace
                .poison_phrases
                .iter()
                .filter(|phrase| {
                    let normalized = phrase.trim().to_lowercase();
                    !normalized.is_empty()
                        && !self
                            .poison_phrases
                            .iter()
                            .any(|p| p.to_lowercase() == normalized)
                })
                .cloned()
                .collect();
            self.poison_phrases.extend(new_phrases);
        }
    }

    pub fn should_inject(&self, geometry: &PromptGeometrySnapshot) -> bool {
        geometry.entropy > self.entropy_threshold && !self.poison_phrases.is_empty()
    }

    pub fn inject_into_sieve(&self, sieve: &mut EpistemicSieve) {
        use crate::omega_engine::omega_engine_trace::AntiMorphismConstraint;

        sieve.constraints.iter_mut().for_each(|constraint| {
            let new_avoidances: Vec<_> = self
                .poison_phrases
                .iter()
                .map(|phrase| format!("AVOID: {}", phrase))
                .filter(|avoidance| !constraint.mandatory_outputs.contains(avoidance))
                .collect();
            constraint.mandatory_outputs.extend(new_avoidances);
        });

        if sieve.constraints.is_empty() && !self.poison_phrases.is_empty() {
            let signature = crate::omega_engine::omega_engine_trace::TrapSignature {
                dominant_trap: self
                    .failure_patterns
                    .first()
                    .cloned()
                    .unwrap_or(TrapDetector::ConceptualAttractorLoop),
                frequency: 1.0,
                average_round_of_failure: 2.0,
                lineage_span: self.traces_ingested,
                cost_burden: 0.0,
                detector_profile: self.failure_patterns.clone(),
                evidence_samples: self.poison_phrases.iter().take(3).cloned().collect(),
            };

            let mut constraint = AntiMorphismConstraint::synthesize(&signature);

            constraint.mandatory_outputs.extend(
                self.poison_phrases
                    .iter()
                    .map(|phrase| format!("AVOID: {}", phrase)),
            );

            constraint.additional_detectors = self.failure_patterns.clone();

            sieve.constraints.push(constraint);
        }

        let new_detectors: Vec<_> = self
            .failure_patterns
            .iter()
            .filter(|p| !sieve.trap_detectors.contains(p))
            .cloned()
            .collect();
        sieve.trap_detectors.extend(new_detectors);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mock_geometry(entropy: f64) -> PromptGeometrySnapshot {
        PromptGeometrySnapshot {
            morphism_type: "test".into(),
            prompt_class: "test".into(),
            entropy,
            coherence: 0.5,
            decidability: 0.5,
            cost: 0.1,
            novelty: 0.3,
            intent_clarity: 0.8,
            hostility: 0.0,
        }
    }

    #[test]
    fn test_empty_memory_does_not_inject() {
        let memory = AntibioticMemory::default();
        let geo = mock_geometry(0.9);
        assert!(!memory.should_inject(&geo));
    }

    #[test]
    fn test_low_entropy_does_not_inject() {
        let mut memory = AntibioticMemory::default();
        memory.poison_phrases.push("hallucinated garbage".into());
        let geo = mock_geometry(0.3);
        assert!(!memory.should_inject(&geo));
    }

    #[test]
    fn test_high_entropy_with_antibodies_injects() {
        let mut memory = AntibioticMemory::default();
        memory.poison_phrases.push("hallucinated garbage".into());
        let geo = mock_geometry(0.9);
        assert!(memory.should_inject(&geo));
    }

    #[test]
    fn test_ingest_deduplicates_phrases() {
        let mut memory = AntibioticMemory::default();

        let trace1 = mock_trace(
            vec!["bad phrase".into()],
            vec![TrapDetector::ElegantNonsense],
        );
        let trace2 = mock_trace(
            vec!["Bad Phrase".into(), "new phrase".into()],
            vec![TrapDetector::ElegantNonsense],
        );

        memory.ingest_trace(&trace1);
        memory.ingest_trace(&trace2);

        assert_eq!(memory.poison_phrases.len(), 2); // "bad phrase" + "new phrase"
        assert_eq!(memory.traces_ingested, 2);
    }

    #[test]
    fn test_no_poison_from_clean_trace() {
        let mut memory = AntibioticMemory::default();

        let trace = mock_trace(
            vec!["suspicious phrase".into()],
            vec![], // No failures
        );
        memory.ingest_trace(&trace);

        assert!(memory.poison_phrases.is_empty());
        assert_eq!(memory.traces_ingested, 1);
    }

    #[test]
    fn test_inject_creates_prophylactic_constraint() {
        let mut memory = AntibioticMemory::default();
        memory.poison_phrases.push("fixednode".into());
        memory
            .failure_patterns
            .push(TrapDetector::FixedNodeApproximation);

        let domain = crate::omega_engine::omega_engine_physics::PhysicsDomain::Unknown;
        let mut sieve = EpistemicSieve::new(&domain);
        assert!(sieve.constraints.is_empty());

        memory.inject_into_sieve(&mut sieve);

        assert_eq!(sieve.constraints.len(), 1);
        assert!(sieve.constraints[0]
            .mandatory_outputs
            .iter()
            .any(|o| o.contains("fixednode")));
    }

    fn mock_trace(
        poison_phrases: Vec<String>,
        failure_patterns: Vec<FailurePattern>,
    ) -> EpistemicTrace {
        use crate::omega_engine::omega_engine_genealogy::MorphismOutcome;
        use crate::omega_engine::omega_engine_sieve::EpistemicVerdict;
        use crate::omega_engine::omega_engine_trace::CategoricalSignatureSnapshot;

        EpistemicTrace {
            morphism_id: "test_morph".into(),
            problem_id: "test_prob".into(),
            generation: 1,
            timestamp: "2026-01-01T00:00:00Z".into(),
            geometry: mock_geometry(0.5),
            signature: CategoricalSignatureSnapshot {
                domain: "test".into(),
                operation: "test".into(),
                tier: 1,
                enrichment: None,
            },
            outcome: MorphismOutcome {
                morphism_id: "test_morph".into(),
                problem_id: "test_prob".into(),
                geometry_vector: None,
                sbe_score: 0.0,
                verdict: EpistemicVerdict::Falsified {
                    reason: "test".into(),
                    primary_trap: None,
                    known_dead_ends: Vec::new(),
                    uncertainty_statement: "test".into(),
                },
                alerts: Vec::new(),
                rounds_used: 1,
                human_validated: false,
                timestamp: "2026-01-01T00:00:00Z".into(),
                epistemic_cost: 0.0,
                purity: 0.0,
                fidelity: 0.0,
                hilbert_bridge: None,
            },
            cognitive_state: None,
            canonical_content: None,
            rounds: Vec::new(),
            raw_phases: Vec::new(),
            ensemble_dynamics: None,
            failure_patterns,
            poison_phrases,
            abstraction_drift_score: 0.0,
            semantic_fingerprint: None,
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__epistemic_immune.rs
