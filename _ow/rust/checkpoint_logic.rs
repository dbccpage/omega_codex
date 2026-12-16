// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l451_cell_cycle_dynamics__checkpoint_logic.rs bytes=32946 sha256=57ebcb6e719308dcf85ff98a25a46275c111f75ece897dc608692bd766a18405
//! --- yaml
//! title: checkpoint_logic
//! lambda: L451
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Cell Cycle Dynamics
//! substrate: Rust
//! ---
//!
//! # Checkpoint Logic - Bistable Switches with Hysteresis
//!
//! ## Categorical Framework
//!
//! Cell cycle checkpoints are modeled as bistable switches exhibiting
//! hysteresis. The transition from Active -> Satisfied is irreversible
//! under normal conditions, corresponding to a saddle-node bifurcation.
//!
//! **Definition (Checkpoint Presheaf):**
//! Let C be the cell cycle category with objects {G1, S, G2, M, G0}.
//! The checkpoint presheaf Check: C^op -> Set assigns to each phase
//! the set of checkpoint conditions that must be satisfied.
//!
//! **Theorem (Checkpoint as Bistable Switch):**
//! Each checkpoint C_i defines a dynamical system on [0,1] with two
//! stable fixed points (Active=0, Satisfied=1) and one unstable fixed
//! point (threshold). The switch exhibits hysteresis:
//!   - threshold_on > threshold_off
//!   - Once satisfied, the checkpoint remains satisfied unless explicitly reset
//!
//! **Proof sketch:**
//! The checkpoint dynamics dx/dt = f(x, signals) has f(x) = x(1-x)(x-theta)
//! for threshold theta in (0,1). Stable points at x=0 and x=1, unstable at
//! x=theta. The hysteresis arises from signal-dependent shifts in theta.
//!
//! ## Checkpoint Types
//!
//! 1. **Restriction Point (G1/S):** Rb phosphorylation releases E2F,
//!    committing the cell to DNA replication.
//! 2. **DNA Damage (G1, G2):** p53/p21 pathway halts cycle if damage detected.
//! 3. **Spindle Assembly (M):** Mad2/BubR1 inhibit APC/C until all
//!    chromosomes are properly attached.
//! 4. **Mitotic Exit:** APC/C activation triggers cyclin B degradation.

use std::collections::BTreeMap;

// ============================================================================
// Core Types: Cell Cycle Phases
// ============================================================================

/// Cell cycle phase as a categorical object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellCyclePhase {
    /// Gap 1: Growth phase, preparation for DNA synthesis
    G1,
    /// Synthesis: DNA replication
    S,
    /// Gap 2: Preparation for mitosis
    G2,
    /// Mitosis: Cell division
    M,
    /// Quiescent state: Exit from cycle (terminal object)
    G0,
}

impl CellCyclePhase {
    /// Returns the successor phase in the cycle (M -> G1 for cycling cells).
    pub fn successor(self) -> Option<Self> {
        match self {
            Self::G1 => Some(Self::S),
            Self::S => Some(Self::G2),
            Self::G2 => Some(Self::M),
            Self::M => Some(Self::G1),
            Self::G0 => None, // Terminal object has no successor
        }
    }

    /// Returns all phases in cycle order.
    pub fn cycle_order() -> [Self; 4] {
        [Self::G1, Self::S, Self::G2, Self::M]
    }
}

// ============================================================================
// Checkpoint Types
// ============================================================================

/// Types of cell cycle checkpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CheckpointType {
    /// G1/S Restriction Point: Rb/E2F switch
    RestrictionPoint,
    /// DNA Damage Checkpoint: p53/p21 mediated
    DnaDamage,
    /// Spindle Assembly Checkpoint: Mad2/BubR1/APC
    SpindleAssembly,
    /// Mitotic Exit: APC/C activation for cyclin destruction
    MitoticExit,
}

impl CheckpointType {
    /// Returns the phase(s) where this checkpoint operates.
    pub fn active_phases(self) -> Vec<CellCyclePhase> {
        match self {
            Self::RestrictionPoint => vec![CellCyclePhase::G1],
            Self::DnaDamage => vec![CellCyclePhase::G1, CellCyclePhase::G2],
            Self::SpindleAssembly => vec![CellCyclePhase::M],
            Self::MitoticExit => vec![CellCyclePhase::M],
        }
    }
}

/// State of a checkpoint: the bistable switch position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckpointState {
    /// Checkpoint is active (blocking progression)
    Active,
    /// Checkpoint conditions satisfied (allowing progression)
    Satisfied,
    /// Checkpoint has been overridden (e.g., in cancer)
    Overridden,
}

impl CheckpointState {
    /// Returns true if the checkpoint allows cell cycle progression.
    pub fn allows_progression(self) -> bool {
        matches!(self, Self::Satisfied | Self::Overridden)
    }
}

// ============================================================================
// Checkpoint Conditions
// ============================================================================

/// A biological signal that contributes to checkpoint satisfaction.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckpointSignal {
    /// Name of the signal/pathway
    pub name: String,
    /// Current signal intensity [0.0, 1.0]
    pub intensity: f64,
    /// Threshold for this signal to count as satisfied
    pub threshold: f64,
    /// True if signal is inhibitory (must be below threshold)
    pub is_inhibitory: bool,
}

impl CheckpointSignal {
    /// Returns true if this signal satisfies its condition.
    pub fn is_satisfied(&self) -> bool {
        match self.is_inhibitory {
            true => self.intensity < self.threshold,
            false => self.intensity >= self.threshold,
        }
    }
}

/// A checkpoint condition: conjunction of multiple signals.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckpointCondition {
    /// Condition name
    pub name: String,
    /// All signals that must be satisfied (logical AND)
    pub signals: Vec<CheckpointSignal>,
}

impl CheckpointCondition {
    /// Returns true if all constituent signals are satisfied.
    pub fn is_satisfied(&self) -> bool {
        self.signals.iter().all(CheckpointSignal::is_satisfied)
    }

    /// Returns the fraction of signals that are satisfied.
    pub fn satisfaction_fraction(&self) -> f64 {
        let total = self.signals.len();
        match total {
            0 => 1.0,
            n => self.signals.iter().filter(|s| s.is_satisfied()).count() as f64 / n as f64,
        }
    }
}

// ============================================================================
// Bistable Switch
// ============================================================================

/// A bistable switch with hysteresis.
///
/// **Theorem (Hysteresis Property):**
/// For a bistable switch with threshold_on > threshold_off:
/// - Transition Active -> Satisfied occurs when signal > threshold_on
/// - Transition Satisfied -> Active occurs when signal < threshold_off
/// - For threshold_off < signal < threshold_on, the state depends on history
///
/// This is the hallmark of a saddle-node bifurcation with hysteresis.
#[derive(Debug, Clone, PartialEq)]
pub struct BistableSwitch {
    /// Threshold to switch from Active to Satisfied
    pub threshold_on: f64,
    /// Threshold to switch from Satisfied to Active
    pub threshold_off: f64,
    /// Current switch state
    pub current_state: CheckpointState,
    /// Current signal level driving the switch
    pub signal_level: f64,
}

impl BistableSwitch {
    /// Creates a new bistable switch with hysteresis.
    ///
    /// **Invariant:** threshold_on >= threshold_off for proper hysteresis.
    pub fn new(threshold_on: f64, threshold_off: f64) -> Self {
        Self {
            threshold_on: threshold_on.max(threshold_off),
            threshold_off: threshold_off.min(threshold_on),
            current_state: CheckpointState::Active,
            signal_level: 0.0,
        }
    }

    /// Updates the switch state based on a new signal level.
    ///
    /// Returns the new state after applying hysteresis logic.
    pub fn update(&self, new_signal: f64) -> Self {
        let new_state = match self.current_state {
            CheckpointState::Active => match new_signal >= self.threshold_on {
                true => CheckpointState::Satisfied,
                false => CheckpointState::Active,
            },
            CheckpointState::Satisfied => match new_signal < self.threshold_off {
                true => CheckpointState::Active,
                false => CheckpointState::Satisfied,
            },
            CheckpointState::Overridden => CheckpointState::Overridden,
        };

        Self {
            threshold_on: self.threshold_on,
            threshold_off: self.threshold_off,
            current_state: new_state,
            signal_level: new_signal,
        }
    }

    /// Returns the hysteresis width (threshold_on - threshold_off).
    pub fn hysteresis_width(&self) -> f64 {
        self.threshold_on - self.threshold_off
    }

    /// Returns true if the signal is in the bistable region.
    pub fn in_bistable_region(&self) -> bool {
        self.signal_level >= self.threshold_off && self.signal_level < self.threshold_on
    }
}

// ============================================================================
// Checkpoint Instance
// ============================================================================

/// A complete checkpoint instance with all its conditions.
#[derive(Debug, Clone)]
pub struct Checkpoint {
    /// Type of checkpoint
    pub checkpoint_type: CheckpointType,
    /// Phase where this checkpoint operates
    pub phase: CellCyclePhase,
    /// The bistable switch governing this checkpoint
    pub switch: BistableSwitch,
    /// All conditions that must be satisfied
    pub conditions: Vec<CheckpointCondition>,
}

impl Checkpoint {
    /// Creates a Restriction Point checkpoint (G1/S).
    ///
    /// **Biological basis:**
    /// - Rb must be hyperphosphorylated (by CycD/CDK4,6 then CycE/CDK2)
    /// - E2F must be released from Rb
    /// - Growth factors must be present
    /// - Cell size must exceed threshold
    pub fn restriction_point() -> Self {
        let conditions = vec![
            CheckpointCondition {
                name: "Rb_phosphorylation".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "CycD_CDK4_activity".into(),
                        intensity: 0.0,
                        threshold: 0.5,
                        is_inhibitory: false,
                    },
                    CheckpointSignal {
                        name: "CycE_CDK2_activity".into(),
                        intensity: 0.0,
                        threshold: 0.3,
                        is_inhibitory: false,
                    },
                ],
            },
            CheckpointCondition {
                name: "growth_factor_signaling".into(),
                signals: vec![CheckpointSignal {
                    name: "MAPK_ERK_activity".into(),
                    intensity: 0.0,
                    threshold: 0.4,
                    is_inhibitory: false,
                }],
            },
            CheckpointCondition {
                name: "cell_size".into(),
                signals: vec![CheckpointSignal {
                    name: "size_ratio".into(),
                    intensity: 0.0,
                    threshold: 0.8,
                    is_inhibitory: false,
                }],
            },
        ];

        Self {
            checkpoint_type: CheckpointType::RestrictionPoint,
            phase: CellCyclePhase::G1,
            switch: BistableSwitch::new(0.7, 0.3),
            conditions,
        }
    }

    /// Creates a DNA Damage checkpoint.
    ///
    /// **Biological basis:**
    /// - p53 must be inactive (not stabilized by DNA damage)
    /// - p21 (CDK inhibitor) must be low
    /// - ATM/ATR signaling must be inactive
    pub fn dna_damage(phase: CellCyclePhase) -> Self {
        let conditions = vec![
            CheckpointCondition {
                name: "p53_pathway".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "p53_active".into(),
                        intensity: 0.0,
                        threshold: 0.3,
                        is_inhibitory: true, // Must be LOW
                    },
                    CheckpointSignal {
                        name: "p21_level".into(),
                        intensity: 0.0,
                        threshold: 0.2,
                        is_inhibitory: true, // Must be LOW
                    },
                ],
            },
            CheckpointCondition {
                name: "dna_damage_response".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "ATM_ATR_activity".into(),
                        intensity: 0.0,
                        threshold: 0.25,
                        is_inhibitory: true, // Must be LOW
                    },
                    CheckpointSignal {
                        name: "gamma_H2AX_foci".into(),
                        intensity: 0.0,
                        threshold: 0.1,
                        is_inhibitory: true, // Must be LOW (few foci)
                    },
                ],
            },
        ];

        Self {
            checkpoint_type: CheckpointType::DnaDamage,
            phase,
            switch: BistableSwitch::new(0.8, 0.2),
            conditions,
        }
    }

    /// Creates a Spindle Assembly Checkpoint (SAC).
    ///
    /// **Biological basis:**
    /// - All kinetochores must be attached to spindle microtubules
    /// - Tension must be established across sister chromatids
    /// - Mad2/BubR1 must be released from kinetochores
    pub fn spindle_assembly() -> Self {
        let conditions = vec![
            CheckpointCondition {
                name: "kinetochore_attachment".into(),
                signals: vec![CheckpointSignal {
                    name: "unattached_kinetochores".into(),
                    intensity: 1.0, // Start with all unattached
                    threshold: 0.01,
                    is_inhibitory: true, // Must be nearly zero
                }],
            },
            CheckpointCondition {
                name: "spindle_tension".into(),
                signals: vec![CheckpointSignal {
                    name: "inter_kinetochore_tension".into(),
                    intensity: 0.0,
                    threshold: 0.8,
                    is_inhibitory: false,
                }],
            },
            CheckpointCondition {
                name: "sac_silencing".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "Mad2_active".into(),
                        intensity: 1.0,
                        threshold: 0.1,
                        is_inhibitory: true, // Must be LOW
                    },
                    CheckpointSignal {
                        name: "BubR1_active".into(),
                        intensity: 1.0,
                        threshold: 0.1,
                        is_inhibitory: true, // Must be LOW
                    },
                ],
            },
        ];

        Self {
            checkpoint_type: CheckpointType::SpindleAssembly,
            phase: CellCyclePhase::M,
            switch: BistableSwitch::new(0.9, 0.1), // Very sharp transition
            conditions,
        }
    }

    /// Returns the aggregate satisfaction level across all conditions.
    pub fn aggregate_satisfaction(&self) -> f64 {
        let total = self.conditions.len();
        match total {
            0 => 1.0,
            n => {
                self.conditions
                    .iter()
                    .map(CheckpointCondition::satisfaction_fraction)
                    .sum::<f64>()
                    / n as f64
            }
        }
    }

    /// Evaluates the checkpoint and returns an updated instance.
    pub fn evaluate(&self) -> Self {
        let satisfaction = self.aggregate_satisfaction();
        let new_switch = self.switch.update(satisfaction);

        Self {
            checkpoint_type: self.checkpoint_type,
            phase: self.phase,
            switch: new_switch,
            conditions: self.conditions.clone(),
        }
    }

    /// Returns true if the checkpoint allows cell cycle progression.
    pub fn allows_progression(&self) -> bool {
        self.switch.current_state.allows_progression()
    }
}

// ============================================================================
// Checkpoint Verdict
// ============================================================================

/// Verdict from checkpoint evaluation.
#[derive(Debug, Clone)]
pub struct CheckpointVerdict {
    /// Phase being evaluated
    pub phase: CellCyclePhase,
    /// All checkpoints for this phase
    pub checkpoints: Vec<Checkpoint>,
    /// Overall decision: can the cell proceed?
    pub can_proceed: bool,
    /// List of unsatisfied checkpoint types
    pub blocking_checkpoints: Vec<CheckpointType>,
    /// Minimum satisfaction across all checkpoints
    pub min_satisfaction: f64,
    /// Is any checkpoint overridden (cancer signature)?
    pub has_override: bool,
}

/// Evaluates all checkpoints for a given phase.
///
/// **Theorem (Checkpoint Conjunction):**
/// The cell can proceed past phase P iff ALL checkpoints at P are satisfied:
///   proceed(P) = AND_{C in Checkpoints(P)} satisfied(C)
///
/// This is the categorical product in Bool: the presheaf Check evaluated
/// at P returns the meet of all checkpoint states.
pub fn evaluate_phase_checkpoints(
    phase: CellCyclePhase,
    checkpoints: &[Checkpoint],
) -> CheckpointVerdict {
    // Filter checkpoints active at this phase
    let phase_checkpoints: Vec<Checkpoint> = checkpoints
        .iter()
        .filter(|c| c.phase == phase)
        .map(Checkpoint::evaluate)
        .collect();

    // Compute blocking checkpoints
    let blocking: Vec<CheckpointType> = phase_checkpoints
        .iter()
        .filter(|c| !c.allows_progression())
        .map(|c| c.checkpoint_type)
        .collect();

    // Check for overrides
    let has_override = phase_checkpoints
        .iter()
        .any(|c| matches!(c.switch.current_state, CheckpointState::Overridden));

    // Minimum satisfaction
    let min_satisfaction = phase_checkpoints
        .iter()
        .map(|c| c.aggregate_satisfaction())
        .fold(1.0_f64, f64::min);

    // Overall decision
    let can_proceed = blocking.is_empty() || has_override;

    CheckpointVerdict {
        phase,
        checkpoints: phase_checkpoints,
        can_proceed,
        blocking_checkpoints: blocking,
        min_satisfaction,
        has_override,
    }
}

// ============================================================================
// Tumor Suppressor Status
// ============================================================================

/// Status of a tumor suppressor gene.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TumorSuppressorStatus {
    /// Both alleles functional
    Wild,
    /// One allele lost/mutated (haploinsufficiency)
    Heterozygous,
    /// Both alleles lost/mutated (complete loss)
    Null,
}

impl TumorSuppressorStatus {
    /// Returns the functional fraction: Wild=1.0, Het=0.5, Null=0.0
    pub fn functional_fraction(self) -> f64 {
        match self {
            Self::Wild => 1.0,
            Self::Heterozygous => 0.5,
            Self::Null => 0.0,
        }
    }
}

/// Tumor suppressor profile for checkpoint override assessment.
#[derive(Debug, Clone)]
pub struct TumorSuppressorProfile {
    /// p53 status (DNA damage checkpoint)
    pub p53: TumorSuppressorStatus,
    /// Rb status (Restriction Point)
    pub rb: TumorSuppressorStatus,
    /// p16/INK4a status (CDK4/6 inhibitor)
    pub p16: TumorSuppressorStatus,
    /// BRCA1/2 status (DNA repair)
    pub brca: TumorSuppressorStatus,
}

impl TumorSuppressorProfile {
    /// Wild type profile (no mutations).
    pub fn wild_type() -> Self {
        Self {
            p53: TumorSuppressorStatus::Wild,
            rb: TumorSuppressorStatus::Wild,
            p16: TumorSuppressorStatus::Wild,
            brca: TumorSuppressorStatus::Wild,
        }
    }

    /// Returns which checkpoints would be overridden by this profile.
    ///
    /// **Theorem (Checkpoint Override):**
    /// Loss of tumor suppressor T overrides checkpoint C if T is essential
    /// for C's function. The override is complete iff T is Null.
    pub fn overridden_checkpoints(&self) -> Vec<CheckpointType> {
        let mut overrides = Vec::new();

        // p53 null -> DNA damage checkpoint override
        match self.p53 {
            TumorSuppressorStatus::Null => overrides.push(CheckpointType::DnaDamage),
            _ => {}
        }

        // Rb null -> Restriction Point override
        match self.rb {
            TumorSuppressorStatus::Null => overrides.push(CheckpointType::RestrictionPoint),
            _ => {}
        }

        overrides
    }

    /// Returns the overall genomic stability score.
    pub fn stability_score(&self) -> f64 {
        let scores = [
            self.p53.functional_fraction(),
            self.rb.functional_fraction(),
            self.p16.functional_fraction(),
            self.brca.functional_fraction(),
        ];
        scores.iter().sum::<f64>() / scores.len() as f64
    }
}

// ============================================================================
// Cancer Risk Assessment
// ============================================================================

/// Cancer risk assessment based on checkpoint integrity.
#[derive(Debug, Clone)]
pub struct CancerRiskVerdict {
    /// Number of overridden checkpoints
    pub overridden_count: usize,
    /// Genomic stability score [0, 1]
    pub stability_score: f64,
    /// Risk level classification
    pub risk_level: CancerRiskLevel,
    /// Specific vulnerabilities identified
    pub vulnerabilities: Vec<String>,
}

/// Cancer risk level classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CancerRiskLevel {
    /// Normal checkpoint function
    Low,
    /// Some checkpoint weakening
    Elevated,
    /// Multiple checkpoint failures
    High,
    /// Complete checkpoint bypass (transformed phenotype)
    Critical,
}

/// Assesses cancer risk based on tumor suppressor profile.
///
/// **Theorem (Multi-Hit Hypothesis):**
/// Cancer transformation requires multiple "hits" (mutations) that
/// collectively disable checkpoint control. The risk increases
/// super-linearly with the number of affected suppressors.
pub fn assess_cancer_risk(profile: &TumorSuppressorProfile) -> CancerRiskVerdict {
    let overridden = profile.overridden_checkpoints();
    let stability = profile.stability_score();

    let risk_level = match (overridden.len(), stability) {
        (0, s) if s > 0.9 => CancerRiskLevel::Low,
        (0, s) if s > 0.7 => CancerRiskLevel::Elevated,
        (1, _) => CancerRiskLevel::Elevated,
        (2, _) => CancerRiskLevel::High,
        _ => CancerRiskLevel::Critical,
    };

    let mut vulnerabilities = Vec::new();

    match profile.p53 {
        TumorSuppressorStatus::Null => vulnerabilities.push("p53_null_dna_damage_bypass".into()),
        TumorSuppressorStatus::Heterozygous => {
            vulnerabilities.push("p53_haploinsufficiency".into())
        }
        _ => {}
    }

    match profile.rb {
        TumorSuppressorStatus::Null => vulnerabilities.push("rb_null_g1s_bypass".into()),
        TumorSuppressorStatus::Heterozygous => vulnerabilities.push("rb_haploinsufficiency".into()),
        _ => {}
    }

    match profile.brca {
        TumorSuppressorStatus::Null => vulnerabilities.push("brca_null_genomic_instability".into()),
        TumorSuppressorStatus::Heterozygous => vulnerabilities.push("brca_carrier".into()),
        _ => {}
    }

    CancerRiskVerdict {
        overridden_count: overridden.len(),
        stability_score: stability,
        risk_level,
        vulnerabilities,
    }
}

// ============================================================================
// Apoptosis Decision
// ============================================================================

/// Decision to undergo programmed cell death.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApoptosisDecision {
    /// Continue living
    Survive,
    /// Initiate programmed cell death
    Apoptose,
}

/// Determines apoptosis decision based on damage and p53 status.
///
/// **Theorem (p53-Mediated Apoptosis):**
/// When DNA damage is severe and irreparable, functional p53 triggers
/// apoptosis to prevent propagation of damaged DNA. This is a
/// terminal morphism in the cell cycle category: f: Any -> Death.
pub fn apoptosis_decision(
    dna_damage_level: f64,
    repair_capacity: f64,
    p53_status: TumorSuppressorStatus,
) -> ApoptosisDecision {
    let damage_threshold = 0.7;
    let repair_effectiveness = repair_capacity * p53_status.functional_fraction();
    let net_damage = dna_damage_level - repair_effectiveness;

    match (net_damage > damage_threshold, p53_status) {
        (true, TumorSuppressorStatus::Wild) => ApoptosisDecision::Apoptose,
        (true, TumorSuppressorStatus::Heterozygous) => {
            // Reduced apoptosis sensitivity
            match net_damage > 0.9 {
                true => ApoptosisDecision::Apoptose,
                false => ApoptosisDecision::Survive,
            }
        }
        (_, TumorSuppressorStatus::Null) => ApoptosisDecision::Survive, // p53 null cannot trigger apoptosis
        _ => ApoptosisDecision::Survive,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // === Bistable Switch Tests ===

    #[test]
    fn test_bistable_hysteresis() {
        let switch = BistableSwitch::new(0.7, 0.3);

        // Start active, signal below threshold_on
        let s1 = switch.update(0.5);
        assert_eq!(
            s1.current_state,
            CheckpointState::Active,
            "Below threshold_on, stays Active"
        );

        // Signal above threshold_on -> Satisfied
        let s2 = s1.update(0.8);
        assert_eq!(
            s2.current_state,
            CheckpointState::Satisfied,
            "Above threshold_on, becomes Satisfied"
        );

        // Signal in bistable region, was Satisfied -> stays Satisfied (hysteresis)
        let s3 = s2.update(0.5);
        assert_eq!(
            s3.current_state,
            CheckpointState::Satisfied,
            "In bistable region after Satisfied, stays Satisfied (hysteresis)"
        );

        // Signal below threshold_off -> Active again
        let s4 = s3.update(0.2);
        assert_eq!(
            s4.current_state,
            CheckpointState::Active,
            "Below threshold_off, returns to Active"
        );
    }

    #[test]
    fn test_hysteresis_width() {
        let switch = BistableSwitch::new(0.8, 0.2);
        assert!(
            (switch.hysteresis_width() - 0.6).abs() < 1e-10,
            "Hysteresis width = threshold_on - threshold_off"
        );
    }

    // === Checkpoint Condition Tests ===

    #[test]
    fn test_signal_satisfaction() {
        let activating = CheckpointSignal {
            name: "activator".into(),
            intensity: 0.8,
            threshold: 0.5,
            is_inhibitory: false,
        };
        assert!(
            activating.is_satisfied(),
            "Activating signal above threshold is satisfied"
        );

        let inhibitory = CheckpointSignal {
            name: "inhibitor".into(),
            intensity: 0.1,
            threshold: 0.3,
            is_inhibitory: true,
        };
        assert!(
            inhibitory.is_satisfied(),
            "Inhibitory signal below threshold is satisfied"
        );
    }

    #[test]
    fn test_condition_conjunction() {
        let condition = CheckpointCondition {
            name: "test".into(),
            signals: vec![
                CheckpointSignal {
                    name: "s1".into(),
                    intensity: 0.9,
                    threshold: 0.5,
                    is_inhibitory: false,
                },
                CheckpointSignal {
                    name: "s2".into(),
                    intensity: 0.1,
                    threshold: 0.3,
                    is_inhibitory: true,
                },
            ],
        };
        assert!(
            condition.is_satisfied(),
            "Condition satisfied when all signals satisfied"
        );
    }

    // === Checkpoint Evaluation Tests ===

    #[test]
    fn test_restriction_point_default_blocked() {
        let checkpoint = Checkpoint::restriction_point();
        assert!(
            !checkpoint.allows_progression(),
            "Default Restriction Point blocks progression (signals at zero)"
        );
    }

    #[test]
    fn test_spindle_assembly_checkpoint() {
        let checkpoint = Checkpoint::spindle_assembly();
        assert_eq!(checkpoint.checkpoint_type, CheckpointType::SpindleAssembly);
        assert_eq!(checkpoint.phase, CellCyclePhase::M);
        assert!(
            !checkpoint.allows_progression(),
            "SAC blocks with unattached kinetochores"
        );
    }

    // === Tumor Suppressor Tests ===

    #[test]
    fn test_wild_type_profile() {
        let profile = TumorSuppressorProfile::wild_type();
        assert!(
            profile.stability_score() > 0.99,
            "Wild type has full stability"
        );
        assert!(
            profile.overridden_checkpoints().is_empty(),
            "Wild type has no overridden checkpoints"
        );
    }

    #[test]
    fn test_p53_null_override() {
        let profile = TumorSuppressorProfile {
            p53: TumorSuppressorStatus::Null,
            rb: TumorSuppressorStatus::Wild,
            p16: TumorSuppressorStatus::Wild,
            brca: TumorSuppressorStatus::Wild,
        };
        let overridden = profile.overridden_checkpoints();
        assert!(
            overridden.contains(&CheckpointType::DnaDamage),
            "p53 null overrides DNA damage checkpoint"
        );
    }

    #[test]
    fn test_cancer_risk_assessment() {
        let high_risk = TumorSuppressorProfile {
            p53: TumorSuppressorStatus::Null,
            rb: TumorSuppressorStatus::Null,
            p16: TumorSuppressorStatus::Wild,
            brca: TumorSuppressorStatus::Heterozygous,
        };
        let verdict = assess_cancer_risk(&high_risk);
        assert_eq!(
            verdict.risk_level,
            CancerRiskLevel::High,
            "Two null tumor suppressors = High risk"
        );
        assert_eq!(verdict.overridden_count, 2);
    }

    // === Apoptosis Tests ===

    #[test]
    fn test_p53_triggers_apoptosis() {
        let decision = apoptosis_decision(0.9, 0.1, TumorSuppressorStatus::Wild);
        assert_eq!(
            decision,
            ApoptosisDecision::Apoptose,
            "High damage + functional p53 = apoptosis"
        );
    }

    #[test]
    fn test_p53_null_survives() {
        let decision = apoptosis_decision(0.95, 0.0, TumorSuppressorStatus::Null);
        assert_eq!(
            decision,
            ApoptosisDecision::Survive,
            "p53 null cannot trigger apoptosis regardless of damage"
        );
    }

    // === Phase Verdict Tests ===

    #[test]
    fn test_phase_checkpoint_evaluation() {
        let checkpoints = vec![
            Checkpoint::restriction_point(),
            Checkpoint::dna_damage(CellCyclePhase::G1),
        ];
        let verdict = evaluate_phase_checkpoints(CellCyclePhase::G1, &checkpoints);

        assert_eq!(verdict.phase, CellCyclePhase::G1);
        assert!(
            !verdict.can_proceed,
            "G1 blocked with default signal levels"
        );
        assert!(!verdict.blocking_checkpoints.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l451_cell_cycle_dynamics__checkpoint_logic.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__checkpoint_logic.rs bytes=21840 sha256=f099d0e316186c20d9495c1ddb6deeba93c97f81a0ca8a173b23f9dbe5f24143

use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellCyclePhase {
    G1,
    S,
    G2,
    M,
    G0,
}

impl CellCyclePhase {
    pub fn successor(self) -> Option<Self> {
        match self {
            Self::G1 => Some(Self::S),
            Self::S => Some(Self::G2),
            Self::G2 => Some(Self::M),
            Self::M => Some(Self::G1),
            Self::G0 => None, // Terminal object has no successor
        }
    }

    pub fn cycle_order() -> [Self; 4] {
        [Self::G1, Self::S, Self::G2, Self::M]
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CheckpointType {
    RestrictionPoint,
    DnaDamage,
    SpindleAssembly,
    MitoticExit,
}

impl CheckpointType {
    pub fn active_phases(self) -> Vec<CellCyclePhase> {
        match self {
            Self::RestrictionPoint => vec![CellCyclePhase::G1],
            Self::DnaDamage => vec![CellCyclePhase::G1, CellCyclePhase::G2],
            Self::SpindleAssembly => vec![CellCyclePhase::M],
            Self::MitoticExit => vec![CellCyclePhase::M],
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckpointState {
    Active,
    Satisfied,
    Overridden,
}

impl CheckpointState {
    pub fn allows_progression(self) -> bool {
        matches!(self, Self::Satisfied | Self::Overridden)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckpointSignal {
    pub name: String,
    pub intensity: f64,
    pub threshold: f64,
    pub is_inhibitory: bool,
}

impl CheckpointSignal {
    pub fn is_satisfied(&self) -> bool {
        match self.is_inhibitory {
            true => self.intensity < self.threshold,
            false => self.intensity >= self.threshold,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckpointCondition {
    pub name: String,
    pub signals: Vec<CheckpointSignal>,
}

impl CheckpointCondition {
    pub fn is_satisfied(&self) -> bool {
        self.signals.iter().all(CheckpointSignal::is_satisfied)
    }

    pub fn satisfaction_fraction(&self) -> f64 {
        let total = self.signals.len();
        match total {
            0 => 1.0,
            n => self.signals.iter().filter(|s| s.is_satisfied()).count() as f64 / n as f64,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct BistableSwitch {
    pub threshold_on: f64,
    pub threshold_off: f64,
    pub current_state: CheckpointState,
    pub signal_level: f64,
}

impl BistableSwitch {
    pub fn new(threshold_on: f64, threshold_off: f64) -> Self {
        Self {
            threshold_on: threshold_on.max(threshold_off),
            threshold_off: threshold_off.min(threshold_on),
            current_state: CheckpointState::Active,
            signal_level: 0.0,
        }
    }

    pub fn update(&self, new_signal: f64) -> Self {
        let new_state = match self.current_state {
            CheckpointState::Active => match new_signal >= self.threshold_on {
                true => CheckpointState::Satisfied,
                false => CheckpointState::Active,
            },
            CheckpointState::Satisfied => match new_signal < self.threshold_off {
                true => CheckpointState::Active,
                false => CheckpointState::Satisfied,
            },
            CheckpointState::Overridden => CheckpointState::Overridden,
        };

        Self {
            threshold_on: self.threshold_on,
            threshold_off: self.threshold_off,
            current_state: new_state,
            signal_level: new_signal,
        }
    }

    pub fn hysteresis_width(&self) -> f64 {
        self.threshold_on - self.threshold_off
    }

    pub fn in_bistable_region(&self) -> bool {
        self.signal_level >= self.threshold_off && self.signal_level < self.threshold_on
    }
}

#[derive(Debug, Clone)]
pub struct Checkpoint {
    pub checkpoint_type: CheckpointType,
    pub phase: CellCyclePhase,
    pub switch: BistableSwitch,
    pub conditions: Vec<CheckpointCondition>,
}

impl Checkpoint {
    pub fn restriction_point() -> Self {
        let conditions = vec![
            CheckpointCondition {
                name: "Rb_phosphorylation".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "CycD_CDK4_activity".into(),
                        intensity: 0.0,
                        threshold: 0.5,
                        is_inhibitory: false,
                    },
                    CheckpointSignal {
                        name: "CycE_CDK2_activity".into(),
                        intensity: 0.0,
                        threshold: 0.3,
                        is_inhibitory: false,
                    },
                ],
            },
            CheckpointCondition {
                name: "growth_factor_signaling".into(),
                signals: vec![CheckpointSignal {
                    name: "MAPK_ERK_activity".into(),
                    intensity: 0.0,
                    threshold: 0.4,
                    is_inhibitory: false,
                }],
            },
            CheckpointCondition {
                name: "cell_size".into(),
                signals: vec![CheckpointSignal {
                    name: "size_ratio".into(),
                    intensity: 0.0,
                    threshold: 0.8,
                    is_inhibitory: false,
                }],
            },
        ];

        Self {
            checkpoint_type: CheckpointType::RestrictionPoint,
            phase: CellCyclePhase::G1,
            switch: BistableSwitch::new(0.7, 0.3),
            conditions,
        }
    }

    pub fn dna_damage(phase: CellCyclePhase) -> Self {
        let conditions = vec![
            CheckpointCondition {
                name: "p53_pathway".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "p53_active".into(),
                        intensity: 0.0,
                        threshold: 0.3,
                        is_inhibitory: true, // Must be LOW
                    },
                    CheckpointSignal {
                        name: "p21_level".into(),
                        intensity: 0.0,
                        threshold: 0.2,
                        is_inhibitory: true, // Must be LOW
                    },
                ],
            },
            CheckpointCondition {
                name: "dna_damage_response".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "ATM_ATR_activity".into(),
                        intensity: 0.0,
                        threshold: 0.25,
                        is_inhibitory: true, // Must be LOW
                    },
                    CheckpointSignal {
                        name: "gamma_H2AX_foci".into(),
                        intensity: 0.0,
                        threshold: 0.1,
                        is_inhibitory: true, // Must be LOW (few foci)
                    },
                ],
            },
        ];

        Self {
            checkpoint_type: CheckpointType::DnaDamage,
            phase,
            switch: BistableSwitch::new(0.8, 0.2),
            conditions,
        }
    }

    pub fn spindle_assembly() -> Self {
        let conditions = vec![
            CheckpointCondition {
                name: "kinetochore_attachment".into(),
                signals: vec![CheckpointSignal {
                    name: "unattached_kinetochores".into(),
                    intensity: 1.0, // Start with all unattached
                    threshold: 0.01,
                    is_inhibitory: true, // Must be nearly zero
                }],
            },
            CheckpointCondition {
                name: "spindle_tension".into(),
                signals: vec![CheckpointSignal {
                    name: "inter_kinetochore_tension".into(),
                    intensity: 0.0,
                    threshold: 0.8,
                    is_inhibitory: false,
                }],
            },
            CheckpointCondition {
                name: "sac_silencing".into(),
                signals: vec![
                    CheckpointSignal {
                        name: "Mad2_active".into(),
                        intensity: 1.0,
                        threshold: 0.1,
                        is_inhibitory: true, // Must be LOW
                    },
                    CheckpointSignal {
                        name: "BubR1_active".into(),
                        intensity: 1.0,
                        threshold: 0.1,
                        is_inhibitory: true, // Must be LOW
                    },
                ],
            },
        ];

        Self {
            checkpoint_type: CheckpointType::SpindleAssembly,
            phase: CellCyclePhase::M,
            switch: BistableSwitch::new(0.9, 0.1), // Very sharp transition
            conditions,
        }
    }

    pub fn aggregate_satisfaction(&self) -> f64 {
        let total = self.conditions.len();
        match total {
            0 => 1.0,
            n => {
                self.conditions
                    .iter()
                    .map(CheckpointCondition::satisfaction_fraction)
                    .sum::<f64>()
                    / n as f64
            }
        }
    }

    pub fn evaluate(&self) -> Self {
        let satisfaction = self.aggregate_satisfaction();
        let new_switch = self.switch.update(satisfaction);

        Self {
            checkpoint_type: self.checkpoint_type,
            phase: self.phase,
            switch: new_switch,
            conditions: self.conditions.clone(),
        }
    }

    pub fn allows_progression(&self) -> bool {
        self.switch.current_state.allows_progression()
    }
}

#[derive(Debug, Clone)]
pub struct CheckpointVerdict {
    pub phase: CellCyclePhase,
    pub checkpoints: Vec<Checkpoint>,
    pub can_proceed: bool,
    pub blocking_checkpoints: Vec<CheckpointType>,
    pub min_satisfaction: f64,
    pub has_override: bool,
}

pub fn evaluate_phase_checkpoints(
    phase: CellCyclePhase,
    checkpoints: &[Checkpoint],
) -> CheckpointVerdict {
    let phase_checkpoints: Vec<Checkpoint> = checkpoints
        .iter()
        .filter(|c| c.phase == phase)
        .map(Checkpoint::evaluate)
        .collect();

    let blocking: Vec<CheckpointType> = phase_checkpoints
        .iter()
        .filter(|c| !c.allows_progression())
        .map(|c| c.checkpoint_type)
        .collect();

    let has_override = phase_checkpoints
        .iter()
        .any(|c| matches!(c.switch.current_state, CheckpointState::Overridden));

    let min_satisfaction = phase_checkpoints
        .iter()
        .map(|c| c.aggregate_satisfaction())
        .fold(1.0_f64, f64::min);

    let can_proceed = blocking.is_empty() || has_override;

    CheckpointVerdict {
        phase,
        checkpoints: phase_checkpoints,
        can_proceed,
        blocking_checkpoints: blocking,
        min_satisfaction,
        has_override,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TumorSuppressorStatus {
    Wild,
    Heterozygous,
    Null,
}

impl TumorSuppressorStatus {
    pub fn functional_fraction(self) -> f64 {
        match self {
            Self::Wild => 1.0,
            Self::Heterozygous => 0.5,
            Self::Null => 0.0,
        }
    }
}

#[derive(Debug, Clone)]
pub struct TumorSuppressorProfile {
    pub p53: TumorSuppressorStatus,
    pub rb: TumorSuppressorStatus,
    pub p16: TumorSuppressorStatus,
    pub brca: TumorSuppressorStatus,
}

impl TumorSuppressorProfile {
    pub fn wild_type() -> Self {
        Self {
            p53: TumorSuppressorStatus::Wild,
            rb: TumorSuppressorStatus::Wild,
            p16: TumorSuppressorStatus::Wild,
            brca: TumorSuppressorStatus::Wild,
        }
    }

    pub fn overridden_checkpoints(&self) -> Vec<CheckpointType> {
        let mut overrides = Vec::new();

        match self.p53 {
            TumorSuppressorStatus::Null => overrides.push(CheckpointType::DnaDamage),
            _ => {}
        }

        match self.rb {
            TumorSuppressorStatus::Null => overrides.push(CheckpointType::RestrictionPoint),
            _ => {}
        }

        overrides
    }

    pub fn stability_score(&self) -> f64 {
        let scores = [
            self.p53.functional_fraction(),
            self.rb.functional_fraction(),
            self.p16.functional_fraction(),
            self.brca.functional_fraction(),
        ];
        scores.iter().sum::<f64>() / scores.len() as f64
    }
}

#[derive(Debug, Clone)]
pub struct CancerRiskVerdict {
    pub overridden_count: usize,
    pub stability_score: f64,
    pub risk_level: CancerRiskLevel,
    pub vulnerabilities: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CancerRiskLevel {
    Low,
    Elevated,
    High,
    Critical,
}

pub fn assess_cancer_risk(profile: &TumorSuppressorProfile) -> CancerRiskVerdict {
    let overridden = profile.overridden_checkpoints();
    let stability = profile.stability_score();

    let risk_level = match (overridden.len(), stability) {
        (0, s) if s > 0.9 => CancerRiskLevel::Low,
        (0, s) if s > 0.7 => CancerRiskLevel::Elevated,
        (1, _) => CancerRiskLevel::Elevated,
        (2, _) => CancerRiskLevel::High,
        _ => CancerRiskLevel::Critical,
    };

    let mut vulnerabilities = Vec::new();

    match profile.p53 {
        TumorSuppressorStatus::Null => vulnerabilities.push("p53_null_dna_damage_bypass".into()),
        TumorSuppressorStatus::Heterozygous => {
            vulnerabilities.push("p53_haploinsufficiency".into())
        }
        _ => {}
    }

    match profile.rb {
        TumorSuppressorStatus::Null => vulnerabilities.push("rb_null_g1s_bypass".into()),
        TumorSuppressorStatus::Heterozygous => vulnerabilities.push("rb_haploinsufficiency".into()),
        _ => {}
    }

    match profile.brca {
        TumorSuppressorStatus::Null => vulnerabilities.push("brca_null_genomic_instability".into()),
        TumorSuppressorStatus::Heterozygous => vulnerabilities.push("brca_carrier".into()),
        _ => {}
    }

    CancerRiskVerdict {
        overridden_count: overridden.len(),
        stability_score: stability,
        risk_level,
        vulnerabilities,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApoptosisDecision {
    Survive,
    Apoptose,
}

pub fn apoptosis_decision(
    dna_damage_level: f64,
    repair_capacity: f64,
    p53_status: TumorSuppressorStatus,
) -> ApoptosisDecision {
    let damage_threshold = 0.7;
    let repair_effectiveness = repair_capacity * p53_status.functional_fraction();
    let net_damage = dna_damage_level - repair_effectiveness;

    match (net_damage > damage_threshold, p53_status) {
        (true, TumorSuppressorStatus::Wild) => ApoptosisDecision::Apoptose,
        (true, TumorSuppressorStatus::Heterozygous) => {
            match net_damage > 0.9 {
                true => ApoptosisDecision::Apoptose,
                false => ApoptosisDecision::Survive,
            }
        }
        (_, TumorSuppressorStatus::Null) => ApoptosisDecision::Survive, // p53 null cannot trigger apoptosis
        _ => ApoptosisDecision::Survive,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bistable_hysteresis() {
        let switch = BistableSwitch::new(0.7, 0.3);

        let s1 = switch.update(0.5);
        assert_eq!(
            s1.current_state,
            CheckpointState::Active,
            "Below threshold_on, stays Active"
        );

        let s2 = s1.update(0.8);
        assert_eq!(
            s2.current_state,
            CheckpointState::Satisfied,
            "Above threshold_on, becomes Satisfied"
        );

        let s3 = s2.update(0.5);
        assert_eq!(
            s3.current_state,
            CheckpointState::Satisfied,
            "In bistable region after Satisfied, stays Satisfied (hysteresis)"
        );

        let s4 = s3.update(0.2);
        assert_eq!(
            s4.current_state,
            CheckpointState::Active,
            "Below threshold_off, returns to Active"
        );
    }

    #[test]
    fn test_hysteresis_width() {
        let switch = BistableSwitch::new(0.8, 0.2);
        assert!(
            (switch.hysteresis_width() - 0.6).abs() < 1e-10,
            "Hysteresis width = threshold_on - threshold_off"
        );
    }

    #[test]
    fn test_signal_satisfaction() {
        let activating = CheckpointSignal {
            name: "activator".into(),
            intensity: 0.8,
            threshold: 0.5,
            is_inhibitory: false,
        };
        assert!(
            activating.is_satisfied(),
            "Activating signal above threshold is satisfied"
        );

        let inhibitory = CheckpointSignal {
            name: "inhibitor".into(),
            intensity: 0.1,
            threshold: 0.3,
            is_inhibitory: true,
        };
        assert!(
            inhibitory.is_satisfied(),
            "Inhibitory signal below threshold is satisfied"
        );
    }

    #[test]
    fn test_condition_conjunction() {
        let condition = CheckpointCondition {
            name: "test".into(),
            signals: vec![
                CheckpointSignal {
                    name: "s1".into(),
                    intensity: 0.9,
                    threshold: 0.5,
                    is_inhibitory: false,
                },
                CheckpointSignal {
                    name: "s2".into(),
                    intensity: 0.1,
                    threshold: 0.3,
                    is_inhibitory: true,
                },
            ],
        };
        assert!(
            condition.is_satisfied(),
            "Condition satisfied when all signals satisfied"
        );
    }

    #[test]
    fn test_restriction_point_default_blocked() {
        let checkpoint = Checkpoint::restriction_point();
        assert!(
            !checkpoint.allows_progression(),
            "Default Restriction Point blocks progression (signals at zero)"
        );
    }

    #[test]
    fn test_spindle_assembly_checkpoint() {
        let checkpoint = Checkpoint::spindle_assembly();
        assert_eq!(checkpoint.checkpoint_type, CheckpointType::SpindleAssembly);
        assert_eq!(checkpoint.phase, CellCyclePhase::M);
        assert!(
            !checkpoint.allows_progression(),
            "SAC blocks with unattached kinetochores"
        );
    }

    #[test]
    fn test_wild_type_profile() {
        let profile = TumorSuppressorProfile::wild_type();
        assert!(
            profile.stability_score() > 0.99,
            "Wild type has full stability"
        );
        assert!(
            profile.overridden_checkpoints().is_empty(),
            "Wild type has no overridden checkpoints"
        );
    }

    #[test]
    fn test_p53_null_override() {
        let profile = TumorSuppressorProfile {
            p53: TumorSuppressorStatus::Null,
            rb: TumorSuppressorStatus::Wild,
            p16: TumorSuppressorStatus::Wild,
            brca: TumorSuppressorStatus::Wild,
        };
        let overridden = profile.overridden_checkpoints();
        assert!(
            overridden.contains(&CheckpointType::DnaDamage),
            "p53 null overrides DNA damage checkpoint"
        );
    }

    #[test]
    fn test_cancer_risk_assessment() {
        let high_risk = TumorSuppressorProfile {
            p53: TumorSuppressorStatus::Null,
            rb: TumorSuppressorStatus::Null,
            p16: TumorSuppressorStatus::Wild,
            brca: TumorSuppressorStatus::Heterozygous,
        };
        let verdict = assess_cancer_risk(&high_risk);
        assert_eq!(
            verdict.risk_level,
            CancerRiskLevel::High,
            "Two null tumor suppressors = High risk"
        );
        assert_eq!(verdict.overridden_count, 2);
    }

    #[test]
    fn test_p53_triggers_apoptosis() {
        let decision = apoptosis_decision(0.9, 0.1, TumorSuppressorStatus::Wild);
        assert_eq!(
            decision,
            ApoptosisDecision::Apoptose,
            "High damage + functional p53 = apoptosis"
        );
    }

    #[test]
    fn test_p53_null_survives() {
        let decision = apoptosis_decision(0.95, 0.0, TumorSuppressorStatus::Null);
        assert_eq!(
            decision,
            ApoptosisDecision::Survive,
            "p53 null cannot trigger apoptosis regardless of damage"
        );
    }

    #[test]
    fn test_phase_checkpoint_evaluation() {
        let checkpoints = vec![
            Checkpoint::restriction_point(),
            Checkpoint::dna_damage(CellCyclePhase::G1),
        ];
        let verdict = evaluate_phase_checkpoints(CellCyclePhase::G1, &checkpoints);

        assert_eq!(verdict.phase, CellCyclePhase::G1);
        assert!(
            !verdict.can_proceed,
            "G1 blocked with default signal levels"
        );
        assert!(!verdict.blocking_checkpoints.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__checkpoint_logic.rs
