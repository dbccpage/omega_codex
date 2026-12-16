// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l451_cell_cycle_dynamics__division_regulation.rs bytes=32437 sha256=94b38ad9f07f794b3c64d7bf18f3ba60ac3a11c23ff326dd277c39f0b31d7df7
//! --- yaml
//! title: division_regulation
//! lambda: L451
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Cell Cycle Dynamics
//! substrate: Rust
//! ---
//!
//! # Division Regulation - Growth Control & Cancer
//!
//! ## Categorical Framework
//!
//! Cell division is the terminal morphism of the cell cycle category:
//! the cell either divides (reset to G1) or exits to G0. This module
//! models the regulators that control this decision.
//!
//! **Definition (Division Functor):**
//! Let Div: CellState -> {Proceed, Arrest, Senescence, Apoptosis} be the
//! division decision functor. Div evaluates multiple presheaves:
//! - Size presheaf: cell volume relative to threshold
//! - Growth signal presheaf: MAPK/ERK, PI3K/AKT activity
//! - Contact presheaf: cell density, Hippo pathway
//! - Telomere presheaf: replicative capacity remaining
//!
//! ## Size Control Models
//!
//! **Theorem (Size Control Trichotomy):**
//! Cells employ one of three size control strategies:
//!
//! 1. **Sizer:** Divide when absolute size exceeds threshold.
//!    Volume_division = V_threshold (constant)
//!
//! 2. **Adder:** Add constant volume per cycle regardless of birth size.
//!    Delta_V = constant, V_division = V_birth + Delta_V
//!
//! 3. **Timer:** Divide after fixed time regardless of size.
//!    T_division = T_fixed
//!
//! **Proof sketch:**
//! Single-cell tracking experiments show distinct correlations:
//! - Sizer: V_division uncorrelated with V_birth
//! - Adder: V_division = V_birth + constant (slope 1 offset)
//! - Timer: V_division / V_birth ~ 2 (doubling)
//!
//! ## Oncogenic Transformation
//!
//! **Theorem (Multi-Hit Carcinogenesis):**
//! Cancer transformation requires multiple genetic "hits":
//! 1. Oncogene activation (constitutive growth signaling)
//! 2. Tumor suppressor loss (checkpoint bypass)
//! 3. Telomere maintenance (immortalization)
//! 4. Metabolic reprogramming (Warburg effect)
//!
//! Each hit is a functor composition that progressively removes
//! regulatory constraints from the division decision.

use std::f64::consts::LN_2;

// ============================================================================
// Size Control Models
// ============================================================================

/// Size control strategy employed by the cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SizeControlModel {
    /// Divide at fixed absolute size
    Sizer,
    /// Add fixed volume per cycle
    Adder,
    /// Divide after fixed time
    Timer,
}

impl SizeControlModel {
    /// Computes division size given birth size and model parameters.
    ///
    /// # Arguments
    /// * `birth_size` - Cell size at birth (arbitrary units)
    /// * `threshold` - For Sizer: division threshold; for Adder: added volume; for Timer: growth rate
    pub fn division_size(&self, birth_size: f64, threshold: f64) -> f64 {
        match self {
            Self::Sizer => threshold,
            Self::Adder => birth_size + threshold,
            Self::Timer => birth_size * 2.0, // Doubles regardless
        }
    }

    /// Returns whether the cell should divide given current size.
    pub fn should_divide(&self, current_size: f64, birth_size: f64, threshold: f64) -> bool {
        current_size >= self.division_size(birth_size, threshold)
    }
}

/// Cell size state for division decisions.
#[derive(Debug, Clone, PartialEq)]
pub struct CellSizeState {
    /// Current cell volume (arbitrary units)
    pub current_volume: f64,
    /// Volume at last division (birth size)
    pub birth_volume: f64,
    /// Size control model employed
    pub model: SizeControlModel,
    /// Model-specific threshold parameter
    pub threshold: f64,
    /// Growth rate (volume per time unit)
    pub growth_rate: f64,
}

impl CellSizeState {
    /// Creates a new cell starting from birth.
    pub fn new_cell(birth_volume: f64, model: SizeControlModel, threshold: f64) -> Self {
        Self {
            current_volume: birth_volume,
            birth_volume,
            model,
            threshold,
            growth_rate: 0.1, // Default growth rate
        }
    }

    /// Grows the cell by one time step.
    pub fn grow(&self, dt: f64) -> Self {
        Self {
            current_volume: self.current_volume + self.growth_rate * dt,
            ..self.clone()
        }
    }

    /// Returns the target division size.
    pub fn target_division_size(&self) -> f64 {
        self.model.division_size(self.birth_volume, self.threshold)
    }

    /// Returns true if size checkpoint is satisfied.
    pub fn size_checkpoint_satisfied(&self) -> bool {
        self.model
            .should_divide(self.current_volume, self.birth_volume, self.threshold)
    }

    /// Returns fraction of target size achieved.
    pub fn size_fraction(&self) -> f64 {
        self.current_volume / self.target_division_size().max(1e-10)
    }
}

// ============================================================================
// Growth Factor Signaling
// ============================================================================

/// Growth factor signaling state.
#[derive(Debug, Clone, PartialEq)]
pub struct GrowthSignal {
    /// Extracellular growth factor level [0, 1]
    pub growth_factor_level: f64,
    /// Receptor density (normalized)
    pub receptor_density: f64,
    /// MAPK/ERK pathway activity [0, 1]
    pub mapk_erk_activity: f64,
    /// PI3K/AKT pathway activity [0, 1]
    pub pi3k_akt_activity: f64,
}

impl GrowthSignal {
    /// Creates a quiescent state (low growth signaling).
    pub fn quiescent() -> Self {
        Self {
            growth_factor_level: 0.0,
            receptor_density: 1.0,
            mapk_erk_activity: 0.0,
            pi3k_akt_activity: 0.0,
        }
    }

    /// Creates a proliferative state (high growth signaling).
    pub fn proliferative() -> Self {
        Self {
            growth_factor_level: 1.0,
            receptor_density: 1.0,
            mapk_erk_activity: 0.8,
            pi3k_akt_activity: 0.7,
        }
    }

    /// Computes signaling from growth factor using receptor binding.
    ///
    /// **Model:**
    /// Activity = GF * Receptors * Coupling_efficiency
    pub fn compute_from_growth_factor(gf_level: f64, receptor_density: f64) -> Self {
        let signal = gf_level * receptor_density;
        let mapk = super::cyclin_oscillations::hill_activation(signal, 0.3, 2.0);
        let akt = super::cyclin_oscillations::hill_activation(signal, 0.4, 2.0);

        Self {
            growth_factor_level: gf_level,
            receptor_density,
            mapk_erk_activity: mapk,
            pi3k_akt_activity: akt,
        }
    }

    /// Returns the aggregate proliferative signal.
    pub fn proliferative_signal(&self) -> f64 {
        (self.mapk_erk_activity + self.pi3k_akt_activity) / 2.0
    }

    /// Returns true if signals support proliferation.
    pub fn supports_proliferation(&self) -> bool {
        self.proliferative_signal() > 0.5
    }
}

// ============================================================================
// Contact Inhibition (Hippo Pathway)
// ============================================================================

/// Contact inhibition state via the Hippo pathway.
///
/// **Biological basis:**
/// At high cell density, cell-cell contacts activate the Hippo kinase
/// cascade (MST1/2 -> LATS1/2 -> YAP/TAZ phosphorylation). Phosphorylated
/// YAP/TAZ is cytoplasmic and inactive, preventing proliferation.
#[derive(Debug, Clone, PartialEq)]
pub struct ContactInhibitionState {
    /// Local cell density (cells per unit area, normalized)
    pub cell_density: f64,
    /// Hippo pathway activity [0, 1] (high = growth inhibition)
    pub hippo_active: f64,
    /// YAP/TAZ nuclear localization [0, 1] (high = pro-growth)
    pub yap_nuclear: f64,
}

impl ContactInhibitionState {
    /// Computes contact inhibition from cell density.
    ///
    /// **Model:**
    /// Hippo activity = Hill(density, K_density, n)
    /// YAP_nuclear = 1 - Hippo_activity
    pub fn from_density(density: f64) -> Self {
        let hippo = super::cyclin_oscillations::hill_activation(density, 0.7, 4.0);
        let yap = 1.0 - hippo;

        Self {
            cell_density: density,
            hippo_active: hippo,
            yap_nuclear: yap,
        }
    }

    /// Returns true if contact inhibition blocks proliferation.
    pub fn is_inhibited(&self) -> bool {
        self.hippo_active > 0.7
    }

    /// Returns the proliferation permissiveness [0, 1].
    pub fn permissiveness(&self) -> f64 {
        self.yap_nuclear
    }
}

// ============================================================================
// Oncogenic Mutations
// ============================================================================

/// An oncogenic mutation that drives proliferation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OncogenicMutation {
    /// Gene name (e.g., "BRAF", "KRAS", "MYC")
    pub gene: String,
    /// Specific mutation (e.g., "V600E", "G12D")
    pub mutation: String,
    /// Effect type
    pub effect: OncogenicEffect,
    /// Primary pathway affected
    pub pathway_affected: String,
}

/// Type of oncogenic effect.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OncogenicEffect {
    /// Constitutive kinase activation
    ConstitutiveActivation,
    /// Loss of GTPase activity (always GTP-bound)
    LossOfGTPase,
    /// Amplification/overexpression
    Amplification,
    /// Dominant negative effect
    DominantNegative,
}

impl OncogenicMutation {
    /// Creates the BRAF V600E mutation (melanoma, thyroid).
    pub fn braf_v600e() -> Self {
        Self {
            gene: "BRAF".into(),
            mutation: "V600E".into(),
            effect: OncogenicEffect::ConstitutiveActivation,
            pathway_affected: "MAPK/ERK".into(),
        }
    }

    /// Creates the KRAS G12D mutation (pancreatic, colorectal).
    pub fn kras_g12d() -> Self {
        Self {
            gene: "KRAS".into(),
            mutation: "G12D".into(),
            effect: OncogenicEffect::LossOfGTPase,
            pathway_affected: "RAS/RAF/MEK/ERK".into(),
        }
    }

    /// Creates MYC amplification.
    pub fn myc_amplification() -> Self {
        Self {
            gene: "MYC".into(),
            mutation: "Amplification".into(),
            effect: OncogenicEffect::Amplification,
            pathway_affected: "Transcription/Cell_Cycle".into(),
        }
    }

    /// Returns the growth signal boost from this mutation.
    pub fn growth_signal_boost(&self) -> f64 {
        match self.effect {
            OncogenicEffect::ConstitutiveActivation => 0.8,
            OncogenicEffect::LossOfGTPase => 0.7,
            OncogenicEffect::Amplification => 0.5,
            OncogenicEffect::DominantNegative => 0.3,
        }
    }
}

// ============================================================================
// Telomere State
// ============================================================================

/// Telomere state tracking replicative capacity.
///
/// **Theorem (Hayflick Limit):**
/// Normal somatic cells have a finite replicative capacity (Hayflick limit)
/// due to the end-replication problem: telomeres shorten with each division.
/// When telomeres reach critical length, the cell enters replicative
/// senescence or triggers apoptosis.
///
/// **Telomere dynamics:**
/// L(n+1) = L(n) - delta_L + telomerase_activity
///
/// For normal cells, telomerase_activity ~ 0, so L decreases monotonically.
/// Cancer cells often reactivate telomerase to achieve immortality.
#[derive(Debug, Clone, PartialEq)]
pub struct TelomereState {
    /// Current telomere length (kb)
    pub length_kb: f64,
    /// Critical threshold below which senescence is triggered (kb)
    pub critical_threshold: f64,
    /// Telomere shortening per division (kb)
    pub shortening_per_division: f64,
    /// Telomerase activity [0, 1] (high in stem cells and cancer)
    pub telomerase_activity: f64,
    /// Number of divisions undergone
    pub divisions: u64,
}

impl TelomereState {
    /// Creates a young cell with long telomeres.
    pub fn young_cell() -> Self {
        Self {
            length_kb: 15.0,
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.0,
            divisions: 0,
        }
    }

    /// Creates an aged cell approaching senescence.
    pub fn aged_cell(divisions: u64) -> Self {
        let length = 15.0 - (divisions as f64 * 0.05);
        Self {
            length_kb: length.max(2.0),
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.0,
            divisions,
        }
    }

    /// Creates an immortalized (telomerase+) cell.
    pub fn immortalized() -> Self {
        Self {
            length_kb: 10.0,
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.8,
            divisions: 0,
        }
    }

    /// Simulates one cell division and returns the post-division state.
    pub fn divide(&self) -> Self {
        let net_shortening = self.shortening_per_division * (1.0 - self.telomerase_activity);
        let new_length = (self.length_kb - net_shortening).max(0.0);

        Self {
            length_kb: new_length,
            divisions: self.divisions + 1,
            ..self.clone()
        }
    }

    /// Returns the estimated remaining divisions before senescence.
    pub fn divisions_remaining(&self) -> u64 {
        let net_shortening = self.shortening_per_division * (1.0 - self.telomerase_activity);
        match net_shortening > 1e-10 {
            true => ((self.length_kb - self.critical_threshold) / net_shortening).max(0.0) as u64,
            false => u64::MAX, // Immortal
        }
    }

    /// Returns true if the cell should enter senescence.
    pub fn should_senesce(&self) -> bool {
        self.length_kb <= self.critical_threshold && self.telomerase_activity < 0.5
    }

    /// Returns true if the cell is immortalized (telomerase+).
    pub fn is_immortalized(&self) -> bool {
        self.telomerase_activity > 0.5
    }
}

// ============================================================================
// Warburg Effect (Metabolic Reprogramming)
// ============================================================================

/// Metabolic state for the Warburg effect assessment.
#[derive(Debug, Clone, PartialEq)]
pub struct MetabolicState {
    /// Oxidative phosphorylation rate (normalized)
    pub oxphos_rate: f64,
    /// Aerobic glycolysis rate (normalized)
    pub glycolysis_rate: f64,
    /// Lactate production rate
    pub lactate_production: f64,
    /// HIF-1alpha activity [0, 1]
    pub hif1a_activity: f64,
}

impl MetabolicState {
    /// Normal differentiated cell metabolism (high OxPhos).
    pub fn normal() -> Self {
        Self {
            oxphos_rate: 0.9,
            glycolysis_rate: 0.1,
            lactate_production: 0.1,
            hif1a_activity: 0.0,
        }
    }

    /// Warburg phenotype (aerobic glycolysis).
    pub fn warburg() -> Self {
        Self {
            oxphos_rate: 0.3,
            glycolysis_rate: 0.8,
            lactate_production: 0.7,
            hif1a_activity: 0.6,
        }
    }

    /// Returns the glycolytic fraction of ATP production.
    pub fn glycolytic_fraction(&self) -> f64 {
        let total = self.oxphos_rate + self.glycolysis_rate;
        match total > 1e-10 {
            true => self.glycolysis_rate / total,
            false => 0.0,
        }
    }

    /// Returns true if Warburg phenotype is present.
    pub fn is_warburg(&self) -> bool {
        self.glycolytic_fraction() > 0.5 && self.lactate_production > 0.3
    }
}

// ============================================================================
// Division Decision
// ============================================================================

/// The final division decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DivisionDecision {
    /// Proceed with division
    Proceed,
    /// Arrest in current phase (reversible)
    Arrest,
    /// Enter replicative senescence (irreversible)
    Senescence,
    /// Trigger apoptosis
    Apoptosis,
}

/// Complete regulation verdict for division decision.
#[derive(Debug, Clone)]
pub struct RegulationVerdict {
    /// Final decision
    pub decision: DivisionDecision,
    /// Size checkpoint satisfied?
    pub size_ok: bool,
    /// Growth signaling sufficient?
    pub growth_ok: bool,
    /// Contact inhibition allowing?
    pub contact_ok: bool,
    /// Telomeres sufficient?
    pub telomere_ok: bool,
    /// Oncogenic driver mutations present?
    pub oncogenic_drivers: Vec<String>,
    /// Is Warburg metabolism present?
    pub warburg_present: bool,
    /// Detailed reason for decision
    pub reason: String,
}

/// Evaluates the division decision based on all regulatory inputs.
///
/// **Theorem (Division Gate Logic):**
/// The division decision is a logical function of multiple checkpoints:
///
/// Proceed = (Size OR Oncogene) AND (Growth OR Oncogene) AND
///           (Contact OR Oncogene) AND Telomere
///
/// Oncogenic mutations bypass size, growth, and contact checkpoints.
/// Telomere checkpoint cannot be bypassed without telomerase.
///
/// If Telomere fails: Senescence (if p53+) or Crisis (if p53-)
pub fn evaluate_division(
    size: &CellSizeState,
    growth: &GrowthSignal,
    contact: &ContactInhibitionState,
    telomere: &TelomereState,
    oncogenes: &[OncogenicMutation],
    metabolism: &MetabolicState,
) -> RegulationVerdict {
    let has_oncogene = !oncogenes.is_empty();
    let oncogene_boost: f64 = oncogenes.iter().map(|o| o.growth_signal_boost()).sum();

    // Evaluate individual checkpoints
    let size_ok = size.size_checkpoint_satisfied() || (has_oncogene && oncogene_boost > 0.5);
    let growth_ok = growth.supports_proliferation() || (has_oncogene && oncogene_boost > 0.3);
    let contact_ok = !contact.is_inhibited() || (has_oncogene && oncogene_boost > 0.4);
    let telomere_ok = !telomere.should_senesce() || telomere.is_immortalized();

    // Warburg check (informational)
    let warburg_present = metabolism.is_warburg();

    // Collect oncogenic driver names
    let oncogenic_drivers: Vec<String> = oncogenes
        .iter()
        .map(|o| format!("{}_{}", o.gene, o.mutation))
        .collect();

    // Decision logic
    let (decision, reason) = match (size_ok, growth_ok, contact_ok, telomere_ok) {
        (true, true, true, true) => (
            DivisionDecision::Proceed,
            "all_checkpoints_satisfied".into(),
        ),
        (_, _, _, false) => match telomere.is_immortalized() {
            true => (
                DivisionDecision::Proceed,
                "telomerase_positive_bypass".into(),
            ),
            false => (DivisionDecision::Senescence, "telomere_exhausted".into()),
        },
        (false, _, _, _) => (
            DivisionDecision::Arrest,
            "size_checkpoint_unsatisfied".into(),
        ),
        (_, false, _, _) => (
            DivisionDecision::Arrest,
            "growth_factor_insufficient".into(),
        ),
        (_, _, false, _) => (DivisionDecision::Arrest, "contact_inhibition_active".into()),
    };

    RegulationVerdict {
        decision,
        size_ok,
        growth_ok,
        contact_ok,
        telomere_ok,
        oncogenic_drivers,
        warburg_present,
        reason,
    }
}

// ============================================================================
// Cancer Hallmark Score
// ============================================================================

/// Assessment of cancer hallmarks (Hanahan & Weinberg).
#[derive(Debug, Clone)]
pub struct CancerHallmarkScore {
    /// Sustaining proliferative signaling
    pub proliferative_signaling: f64,
    /// Evading growth suppressors
    pub evading_suppressors: f64,
    /// Resisting cell death
    pub resisting_death: f64,
    /// Enabling replicative immortality
    pub replicative_immortality: f64,
    /// Deregulating cellular metabolism
    pub deregulated_metabolism: f64,
    /// Total hallmark score [0, 5]
    pub total_score: f64,
    /// Is this a transformed (cancer) phenotype?
    pub is_transformed: bool,
}

/// Computes cancer hallmark score from cell state.
pub fn compute_cancer_hallmarks(
    growth: &GrowthSignal,
    suppressor_profile: &super::checkpoint_logic::TumorSuppressorProfile,
    telomere: &TelomereState,
    metabolism: &MetabolicState,
    oncogenes: &[OncogenicMutation],
) -> CancerHallmarkScore {
    // 1. Proliferative signaling: boosted by oncogenes
    let oncogene_signal: f64 = oncogenes.iter().map(|o| o.growth_signal_boost()).sum();
    let proliferative = (growth.proliferative_signal() + oncogene_signal).min(1.0);

    // 2. Evading suppressors: based on tumor suppressor loss
    let evading = 1.0 - suppressor_profile.stability_score();

    // 3. Resisting cell death: p53 loss
    let resisting = 1.0 - suppressor_profile.p53.functional_fraction();

    // 4. Replicative immortality: telomerase activity
    let immortality = telomere.telomerase_activity;

    // 5. Deregulated metabolism: Warburg effect
    let metabolism_dereg = match metabolism.is_warburg() {
        true => metabolism.glycolytic_fraction(),
        false => 0.0,
    };

    let total = proliferative + evading + resisting + immortality + metabolism_dereg;
    let is_transformed = total > 3.0;

    CancerHallmarkScore {
        proliferative_signaling: proliferative,
        evading_suppressors: evading,
        resisting_death: resisting,
        replicative_immortality: immortality,
        deregulated_metabolism: metabolism_dereg,
        total_score: total,
        is_transformed,
    }
}

// ============================================================================
// Population Doubling Time
// ============================================================================

/// Estimates population doubling time from growth parameters.
///
/// **Formula:**
/// T_double = ln(2) / k_growth
///
/// where k_growth is the effective growth rate accounting for
/// death and arrest fractions.
pub fn population_doubling_time(
    growth_rate: f64,
    death_fraction: f64,
    arrest_fraction: f64,
) -> f64 {
    let effective_growth = growth_rate * (1.0 - death_fraction) * (1.0 - arrest_fraction);
    match effective_growth > 1e-10 {
        true => LN_2 / effective_growth,
        false => f64::INFINITY,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // === Size Control Tests ===

    #[test]
    fn test_sizer_model() {
        let model = SizeControlModel::Sizer;
        assert_eq!(
            model.division_size(50.0, 100.0),
            100.0,
            "Sizer divides at fixed threshold"
        );
        assert!(!model.should_divide(80.0, 50.0, 100.0));
        assert!(model.should_divide(110.0, 50.0, 100.0));
    }

    #[test]
    fn test_adder_model() {
        let model = SizeControlModel::Adder;
        assert_eq!(
            model.division_size(50.0, 30.0),
            80.0,
            "Adder adds fixed volume"
        );
        assert!(model.should_divide(85.0, 50.0, 30.0));
    }

    #[test]
    fn test_timer_model() {
        let model = SizeControlModel::Timer;
        assert_eq!(model.division_size(50.0, 0.0), 100.0, "Timer doubles size");
    }

    #[test]
    fn test_cell_size_growth() {
        let cell = CellSizeState::new_cell(50.0, SizeControlModel::Sizer, 100.0);
        let grown = cell.grow(100.0); // Grow for 100 time units
        assert!(grown.current_volume > cell.current_volume);
    }

    // === Growth Signaling Tests ===

    #[test]
    fn test_quiescent_signal() {
        let signal = GrowthSignal::quiescent();
        assert!(
            !signal.supports_proliferation(),
            "Quiescent cells don't proliferate"
        );
    }

    #[test]
    fn test_proliferative_signal() {
        let signal = GrowthSignal::proliferative();
        assert!(
            signal.supports_proliferation(),
            "Proliferative signal supports division"
        );
    }

    #[test]
    fn test_signal_from_growth_factor() {
        let high_gf = GrowthSignal::compute_from_growth_factor(1.0, 1.0);
        let low_gf = GrowthSignal::compute_from_growth_factor(0.1, 1.0);
        assert!(high_gf.proliferative_signal() > low_gf.proliferative_signal());
    }

    // === Contact Inhibition Tests ===

    #[test]
    fn test_low_density_no_inhibition() {
        let contact = ContactInhibitionState::from_density(0.2);
        assert!(
            !contact.is_inhibited(),
            "Low density: no contact inhibition"
        );
    }

    #[test]
    fn test_high_density_inhibition() {
        let contact = ContactInhibitionState::from_density(0.95);
        assert!(contact.is_inhibited(), "High density: contact inhibited");
    }

    // === Telomere Tests ===

    #[test]
    fn test_young_cell_can_divide() {
        let tel = TelomereState::young_cell();
        assert!(!tel.should_senesce(), "Young cell has telomere capacity");
        assert!(tel.divisions_remaining() > 100);
    }

    #[test]
    fn test_telomere_shortening() {
        let young = TelomereState::young_cell();
        let after_division = young.divide();
        assert!(
            after_division.length_kb < young.length_kb,
            "Telomeres shorten after division"
        );
        assert_eq!(after_division.divisions, 1);
    }

    #[test]
    fn test_aged_cell_senescence() {
        let aged = TelomereState::aged_cell(200);
        assert!(
            aged.should_senesce() || aged.length_kb <= aged.critical_threshold,
            "Highly divided cell approaches senescence"
        );
    }

    #[test]
    fn test_immortalized_cell() {
        let immortal = TelomereState::immortalized();
        assert!(immortal.is_immortalized());
        assert_eq!(
            immortal.divisions_remaining(),
            u64::MAX,
            "Immortalized cell has unlimited divisions"
        );
    }

    // === Oncogenic Mutation Tests ===

    #[test]
    fn test_oncogene_boost() {
        let braf = OncogenicMutation::braf_v600e();
        assert!(
            braf.growth_signal_boost() > 0.5,
            "BRAF V600E provides strong growth boost"
        );
    }

    // === Metabolic Tests ===

    #[test]
    fn test_normal_metabolism() {
        let normal = MetabolicState::normal();
        assert!(!normal.is_warburg(), "Normal cells don't show Warburg");
    }

    #[test]
    fn test_warburg_metabolism() {
        let warburg = MetabolicState::warburg();
        assert!(warburg.is_warburg(), "Warburg phenotype detected");
        assert!(warburg.glycolytic_fraction() > 0.5);
    }

    // === Division Decision Tests ===

    #[test]
    fn test_normal_cell_arrest_without_growth() {
        let size = CellSizeState::new_cell(100.0, SizeControlModel::Sizer, 100.0);
        let growth = GrowthSignal::quiescent();
        let contact = ContactInhibitionState::from_density(0.3);
        let telomere = TelomereState::young_cell();
        let metabolism = MetabolicState::normal();

        let verdict = evaluate_division(&size, &growth, &contact, &telomere, &[], &metabolism);
        assert_eq!(
            verdict.decision,
            DivisionDecision::Arrest,
            "Cell arrests without growth signal"
        );
    }

    #[test]
    fn test_oncogene_bypasses_checkpoints() {
        let size = CellSizeState::new_cell(50.0, SizeControlModel::Sizer, 100.0); // Too small
        let growth = GrowthSignal::quiescent(); // No growth signal
        let contact = ContactInhibitionState::from_density(0.3);
        let telomere = TelomereState::immortalized(); // Must be immortal
        let oncogenes = vec![
            OncogenicMutation::braf_v600e(),
            OncogenicMutation::kras_g12d(),
        ];
        let metabolism = MetabolicState::warburg();

        let verdict =
            evaluate_division(&size, &growth, &contact, &telomere, &oncogenes, &metabolism);
        assert_eq!(
            verdict.decision,
            DivisionDecision::Proceed,
            "Oncogenes bypass size and growth checkpoints"
        );
        assert!(verdict.oncogenic_drivers.len() >= 2);
    }

    #[test]
    fn test_telomere_triggers_senescence() {
        let size = CellSizeState::new_cell(100.0, SizeControlModel::Sizer, 100.0);
        let growth = GrowthSignal::proliferative();
        let contact = ContactInhibitionState::from_density(0.3);
        let telomere = TelomereState {
            length_kb: 2.0, // Below critical
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.0,
            divisions: 200,
        };
        let metabolism = MetabolicState::normal();

        let verdict = evaluate_division(&size, &growth, &contact, &telomere, &[], &metabolism);
        assert_eq!(
            verdict.decision,
            DivisionDecision::Senescence,
            "Telomere exhaustion triggers senescence"
        );
    }

    // === Cancer Hallmark Tests ===

    #[test]
    fn test_normal_cell_low_hallmark_score() {
        let growth = GrowthSignal::proliferative();
        let suppressor = super::checkpoint_logic::TumorSuppressorProfile::wild_type();
        let telomere = TelomereState::young_cell();
        let metabolism = MetabolicState::normal();

        let score = compute_cancer_hallmarks(&growth, &suppressor, &telomere, &metabolism, &[]);
        assert!(!score.is_transformed, "Normal cell is not transformed");
        assert!(score.total_score < 3.0);
    }

    #[test]
    fn test_transformed_cell_high_hallmark_score() {
        let growth = GrowthSignal::proliferative();
        let suppressor = super::checkpoint_logic::TumorSuppressorProfile {
            p53: super::checkpoint_logic::TumorSuppressorStatus::Null,
            rb: super::checkpoint_logic::TumorSuppressorStatus::Null,
            p16: super::checkpoint_logic::TumorSuppressorStatus::Wild,
            brca: super::checkpoint_logic::TumorSuppressorStatus::Wild,
        };
        let telomere = TelomereState::immortalized();
        let metabolism = MetabolicState::warburg();
        let oncogenes = vec![OncogenicMutation::braf_v600e()];

        let score =
            compute_cancer_hallmarks(&growth, &suppressor, &telomere, &metabolism, &oncogenes);
        assert!(
            score.is_transformed,
            "Cell with multiple hallmarks is transformed"
        );
        assert!(score.total_score > 3.0);
    }

    // === Population Doubling Tests ===

    #[test]
    fn test_doubling_time() {
        let t = population_doubling_time(0.1, 0.0, 0.0);
        let expected = LN_2 / 0.1;
        assert!((t - expected).abs() < 1e-6);
    }

    #[test]
    fn test_doubling_time_with_death() {
        let no_death = population_doubling_time(0.1, 0.0, 0.0);
        let with_death = population_doubling_time(0.1, 0.3, 0.0);
        assert!(
            with_death > no_death,
            "Death fraction increases doubling time"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l451_cell_cycle_dynamics__division_regulation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__division_regulation.rs bytes=21222 sha256=aa86f56c7e15279295d7a6c8da4f15fcf872ab599290847d35c356474a68554a

use std::f64::consts::LN_2;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SizeControlModel {
    Sizer,
    Adder,
    Timer,
}

impl SizeControlModel {
    pub fn division_size(&self, birth_size: f64, threshold: f64) -> f64 {
        match self {
            Self::Sizer => threshold,
            Self::Adder => birth_size + threshold,
            Self::Timer => birth_size * 2.0, // Doubles regardless
        }
    }

    pub fn should_divide(&self, current_size: f64, birth_size: f64, threshold: f64) -> bool {
        current_size >= self.division_size(birth_size, threshold)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CellSizeState {
    pub current_volume: f64,
    pub birth_volume: f64,
    pub model: SizeControlModel,
    pub threshold: f64,
    pub growth_rate: f64,
}

impl CellSizeState {
    pub fn new_cell(birth_volume: f64, model: SizeControlModel, threshold: f64) -> Self {
        Self {
            current_volume: birth_volume,
            birth_volume,
            model,
            threshold,
            growth_rate: 0.1, // Default growth rate
        }
    }

    pub fn grow(&self, dt: f64) -> Self {
        Self {
            current_volume: self.current_volume + self.growth_rate * dt,
            ..self.clone()
        }
    }

    pub fn target_division_size(&self) -> f64 {
        self.model.division_size(self.birth_volume, self.threshold)
    }

    pub fn size_checkpoint_satisfied(&self) -> bool {
        self.model
            .should_divide(self.current_volume, self.birth_volume, self.threshold)
    }

    pub fn size_fraction(&self) -> f64 {
        self.current_volume / self.target_division_size().max(1e-10)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct GrowthSignal {
    pub growth_factor_level: f64,
    pub receptor_density: f64,
    pub mapk_erk_activity: f64,
    pub pi3k_akt_activity: f64,
}

impl GrowthSignal {
    pub fn quiescent() -> Self {
        Self {
            growth_factor_level: 0.0,
            receptor_density: 1.0,
            mapk_erk_activity: 0.0,
            pi3k_akt_activity: 0.0,
        }
    }

    pub fn proliferative() -> Self {
        Self {
            growth_factor_level: 1.0,
            receptor_density: 1.0,
            mapk_erk_activity: 0.8,
            pi3k_akt_activity: 0.7,
        }
    }

    pub fn compute_from_growth_factor(gf_level: f64, receptor_density: f64) -> Self {
        let signal = gf_level * receptor_density;
        let mapk = super::cyclin_oscillations::hill_activation(signal, 0.3, 2.0);
        let akt = super::cyclin_oscillations::hill_activation(signal, 0.4, 2.0);

        Self {
            growth_factor_level: gf_level,
            receptor_density,
            mapk_erk_activity: mapk,
            pi3k_akt_activity: akt,
        }
    }

    pub fn proliferative_signal(&self) -> f64 {
        (self.mapk_erk_activity + self.pi3k_akt_activity) / 2.0
    }

    pub fn supports_proliferation(&self) -> bool {
        self.proliferative_signal() > 0.5
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ContactInhibitionState {
    pub cell_density: f64,
    pub hippo_active: f64,
    pub yap_nuclear: f64,
}

impl ContactInhibitionState {
    pub fn from_density(density: f64) -> Self {
        let hippo = super::cyclin_oscillations::hill_activation(density, 0.7, 4.0);
        let yap = 1.0 - hippo;

        Self {
            cell_density: density,
            hippo_active: hippo,
            yap_nuclear: yap,
        }
    }

    pub fn is_inhibited(&self) -> bool {
        self.hippo_active > 0.7
    }

    pub fn permissiveness(&self) -> f64 {
        self.yap_nuclear
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OncogenicMutation {
    pub gene: String,
    pub mutation: String,
    pub effect: OncogenicEffect,
    pub pathway_affected: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OncogenicEffect {
    ConstitutiveActivation,
    LossOfGTPase,
    Amplification,
    DominantNegative,
}

impl OncogenicMutation {
    pub fn braf_v600e() -> Self {
        Self {
            gene: "BRAF".into(),
            mutation: "V600E".into(),
            effect: OncogenicEffect::ConstitutiveActivation,
            pathway_affected: "MAPK/ERK".into(),
        }
    }

    pub fn kras_g12d() -> Self {
        Self {
            gene: "KRAS".into(),
            mutation: "G12D".into(),
            effect: OncogenicEffect::LossOfGTPase,
            pathway_affected: "RAS/RAF/MEK/ERK".into(),
        }
    }

    pub fn myc_amplification() -> Self {
        Self {
            gene: "MYC".into(),
            mutation: "Amplification".into(),
            effect: OncogenicEffect::Amplification,
            pathway_affected: "Transcription/Cell_Cycle".into(),
        }
    }

    pub fn growth_signal_boost(&self) -> f64 {
        match self.effect {
            OncogenicEffect::ConstitutiveActivation => 0.8,
            OncogenicEffect::LossOfGTPase => 0.7,
            OncogenicEffect::Amplification => 0.5,
            OncogenicEffect::DominantNegative => 0.3,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct TelomereState {
    pub length_kb: f64,
    pub critical_threshold: f64,
    pub shortening_per_division: f64,
    pub telomerase_activity: f64,
    pub divisions: u64,
}

impl TelomereState {
    pub fn young_cell() -> Self {
        Self {
            length_kb: 15.0,
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.0,
            divisions: 0,
        }
    }

    pub fn aged_cell(divisions: u64) -> Self {
        let length = 15.0 - (divisions as f64 * 0.05);
        Self {
            length_kb: length.max(2.0),
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.0,
            divisions,
        }
    }

    pub fn immortalized() -> Self {
        Self {
            length_kb: 10.0,
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.8,
            divisions: 0,
        }
    }

    pub fn divide(&self) -> Self {
        let net_shortening = self.shortening_per_division * (1.0 - self.telomerase_activity);
        let new_length = (self.length_kb - net_shortening).max(0.0);

        Self {
            length_kb: new_length,
            divisions: self.divisions + 1,
            ..self.clone()
        }
    }

    pub fn divisions_remaining(&self) -> u64 {
        let net_shortening = self.shortening_per_division * (1.0 - self.telomerase_activity);
        match net_shortening > 1e-10 {
            true => ((self.length_kb - self.critical_threshold) / net_shortening).max(0.0) as u64,
            false => u64::MAX, // Immortal
        }
    }

    pub fn should_senesce(&self) -> bool {
        self.length_kb <= self.critical_threshold && self.telomerase_activity < 0.5
    }

    pub fn is_immortalized(&self) -> bool {
        self.telomerase_activity > 0.5
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct MetabolicState {
    pub oxphos_rate: f64,
    pub glycolysis_rate: f64,
    pub lactate_production: f64,
    pub hif1a_activity: f64,
}

impl MetabolicState {
    pub fn normal() -> Self {
        Self {
            oxphos_rate: 0.9,
            glycolysis_rate: 0.1,
            lactate_production: 0.1,
            hif1a_activity: 0.0,
        }
    }

    pub fn warburg() -> Self {
        Self {
            oxphos_rate: 0.3,
            glycolysis_rate: 0.8,
            lactate_production: 0.7,
            hif1a_activity: 0.6,
        }
    }

    pub fn glycolytic_fraction(&self) -> f64 {
        let total = self.oxphos_rate + self.glycolysis_rate;
        match total > 1e-10 {
            true => self.glycolysis_rate / total,
            false => 0.0,
        }
    }

    pub fn is_warburg(&self) -> bool {
        self.glycolytic_fraction() > 0.5 && self.lactate_production > 0.3
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DivisionDecision {
    Proceed,
    Arrest,
    Senescence,
    Apoptosis,
}

#[derive(Debug, Clone)]
pub struct RegulationVerdict {
    pub decision: DivisionDecision,
    pub size_ok: bool,
    pub growth_ok: bool,
    pub contact_ok: bool,
    pub telomere_ok: bool,
    pub oncogenic_drivers: Vec<String>,
    pub warburg_present: bool,
    pub reason: String,
}

pub fn evaluate_division(
    size: &CellSizeState,
    growth: &GrowthSignal,
    contact: &ContactInhibitionState,
    telomere: &TelomereState,
    oncogenes: &[OncogenicMutation],
    metabolism: &MetabolicState,
) -> RegulationVerdict {
    let has_oncogene = !oncogenes.is_empty();
    let oncogene_boost: f64 = oncogenes.iter().map(|o| o.growth_signal_boost()).sum();

    let size_ok = size.size_checkpoint_satisfied() || (has_oncogene && oncogene_boost > 0.5);
    let growth_ok = growth.supports_proliferation() || (has_oncogene && oncogene_boost > 0.3);
    let contact_ok = !contact.is_inhibited() || (has_oncogene && oncogene_boost > 0.4);
    let telomere_ok = !telomere.should_senesce() || telomere.is_immortalized();

    let warburg_present = metabolism.is_warburg();

    let oncogenic_drivers: Vec<String> = oncogenes
        .iter()
        .map(|o| format!("{}_{}", o.gene, o.mutation))
        .collect();

    let (decision, reason) = match (size_ok, growth_ok, contact_ok, telomere_ok) {
        (true, true, true, true) => (
            DivisionDecision::Proceed,
            "all_checkpoints_satisfied".into(),
        ),
        (_, _, _, false) => match telomere.is_immortalized() {
            true => (
                DivisionDecision::Proceed,
                "telomerase_positive_bypass".into(),
            ),
            false => (DivisionDecision::Senescence, "telomere_exhausted".into()),
        },
        (false, _, _, _) => (
            DivisionDecision::Arrest,
            "size_checkpoint_unsatisfied".into(),
        ),
        (_, false, _, _) => (
            DivisionDecision::Arrest,
            "growth_factor_insufficient".into(),
        ),
        (_, _, false, _) => (DivisionDecision::Arrest, "contact_inhibition_active".into()),
    };

    RegulationVerdict {
        decision,
        size_ok,
        growth_ok,
        contact_ok,
        telomere_ok,
        oncogenic_drivers,
        warburg_present,
        reason,
    }
}

#[derive(Debug, Clone)]
pub struct CancerHallmarkScore {
    pub proliferative_signaling: f64,
    pub evading_suppressors: f64,
    pub resisting_death: f64,
    pub replicative_immortality: f64,
    pub deregulated_metabolism: f64,
    pub total_score: f64,
    pub is_transformed: bool,
}

pub fn compute_cancer_hallmarks(
    growth: &GrowthSignal,
    suppressor_profile: &super::checkpoint_logic::TumorSuppressorProfile,
    telomere: &TelomereState,
    metabolism: &MetabolicState,
    oncogenes: &[OncogenicMutation],
) -> CancerHallmarkScore {
    let oncogene_signal: f64 = oncogenes.iter().map(|o| o.growth_signal_boost()).sum();
    let proliferative = (growth.proliferative_signal() + oncogene_signal).min(1.0);

    let evading = 1.0 - suppressor_profile.stability_score();

    let resisting = 1.0 - suppressor_profile.p53.functional_fraction();

    let immortality = telomere.telomerase_activity;

    let metabolism_dereg = match metabolism.is_warburg() {
        true => metabolism.glycolytic_fraction(),
        false => 0.0,
    };

    let total = proliferative + evading + resisting + immortality + metabolism_dereg;
    let is_transformed = total > 3.0;

    CancerHallmarkScore {
        proliferative_signaling: proliferative,
        evading_suppressors: evading,
        resisting_death: resisting,
        replicative_immortality: immortality,
        deregulated_metabolism: metabolism_dereg,
        total_score: total,
        is_transformed,
    }
}

pub fn population_doubling_time(
    growth_rate: f64,
    death_fraction: f64,
    arrest_fraction: f64,
) -> f64 {
    let effective_growth = growth_rate * (1.0 - death_fraction) * (1.0 - arrest_fraction);
    match effective_growth > 1e-10 {
        true => LN_2 / effective_growth,
        false => f64::INFINITY,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sizer_model() {
        let model = SizeControlModel::Sizer;
        assert_eq!(
            model.division_size(50.0, 100.0),
            100.0,
            "Sizer divides at fixed threshold"
        );
        assert!(!model.should_divide(80.0, 50.0, 100.0));
        assert!(model.should_divide(110.0, 50.0, 100.0));
    }

    #[test]
    fn test_adder_model() {
        let model = SizeControlModel::Adder;
        assert_eq!(
            model.division_size(50.0, 30.0),
            80.0,
            "Adder adds fixed volume"
        );
        assert!(model.should_divide(85.0, 50.0, 30.0));
    }

    #[test]
    fn test_timer_model() {
        let model = SizeControlModel::Timer;
        assert_eq!(model.division_size(50.0, 0.0), 100.0, "Timer doubles size");
    }

    #[test]
    fn test_cell_size_growth() {
        let cell = CellSizeState::new_cell(50.0, SizeControlModel::Sizer, 100.0);
        let grown = cell.grow(100.0); // Grow for 100 time units
        assert!(grown.current_volume > cell.current_volume);
    }

    #[test]
    fn test_quiescent_signal() {
        let signal = GrowthSignal::quiescent();
        assert!(
            !signal.supports_proliferation(),
            "Quiescent cells don't proliferate"
        );
    }

    #[test]
    fn test_proliferative_signal() {
        let signal = GrowthSignal::proliferative();
        assert!(
            signal.supports_proliferation(),
            "Proliferative signal supports division"
        );
    }

    #[test]
    fn test_signal_from_growth_factor() {
        let high_gf = GrowthSignal::compute_from_growth_factor(1.0, 1.0);
        let low_gf = GrowthSignal::compute_from_growth_factor(0.1, 1.0);
        assert!(high_gf.proliferative_signal() > low_gf.proliferative_signal());
    }

    #[test]
    fn test_low_density_no_inhibition() {
        let contact = ContactInhibitionState::from_density(0.2);
        assert!(
            !contact.is_inhibited(),
            "Low density: no contact inhibition"
        );
    }

    #[test]
    fn test_high_density_inhibition() {
        let contact = ContactInhibitionState::from_density(0.95);
        assert!(contact.is_inhibited(), "High density: contact inhibited");
    }

    #[test]
    fn test_young_cell_can_divide() {
        let tel = TelomereState::young_cell();
        assert!(!tel.should_senesce(), "Young cell has telomere capacity");
        assert!(tel.divisions_remaining() > 100);
    }

    #[test]
    fn test_telomere_shortening() {
        let young = TelomereState::young_cell();
        let after_division = young.divide();
        assert!(
            after_division.length_kb < young.length_kb,
            "Telomeres shorten after division"
        );
        assert_eq!(after_division.divisions, 1);
    }

    #[test]
    fn test_aged_cell_senescence() {
        let aged = TelomereState::aged_cell(200);
        assert!(
            aged.should_senesce() || aged.length_kb <= aged.critical_threshold,
            "Highly divided cell approaches senescence"
        );
    }

    #[test]
    fn test_immortalized_cell() {
        let immortal = TelomereState::immortalized();
        assert!(immortal.is_immortalized());
        assert_eq!(
            immortal.divisions_remaining(),
            u64::MAX,
            "Immortalized cell has unlimited divisions"
        );
    }

    #[test]
    fn test_oncogene_boost() {
        let braf = OncogenicMutation::braf_v600e();
        assert!(
            braf.growth_signal_boost() > 0.5,
            "BRAF V600E provides strong growth boost"
        );
    }

    #[test]
    fn test_normal_metabolism() {
        let normal = MetabolicState::normal();
        assert!(!normal.is_warburg(), "Normal cells don't show Warburg");
    }

    #[test]
    fn test_warburg_metabolism() {
        let warburg = MetabolicState::warburg();
        assert!(warburg.is_warburg(), "Warburg phenotype detected");
        assert!(warburg.glycolytic_fraction() > 0.5);
    }

    #[test]
    fn test_normal_cell_arrest_without_growth() {
        let size = CellSizeState::new_cell(100.0, SizeControlModel::Sizer, 100.0);
        let growth = GrowthSignal::quiescent();
        let contact = ContactInhibitionState::from_density(0.3);
        let telomere = TelomereState::young_cell();
        let metabolism = MetabolicState::normal();

        let verdict = evaluate_division(&size, &growth, &contact, &telomere, &[], &metabolism);
        assert_eq!(
            verdict.decision,
            DivisionDecision::Arrest,
            "Cell arrests without growth signal"
        );
    }

    #[test]
    fn test_oncogene_bypasses_checkpoints() {
        let size = CellSizeState::new_cell(50.0, SizeControlModel::Sizer, 100.0); // Too small
        let growth = GrowthSignal::quiescent(); // No growth signal
        let contact = ContactInhibitionState::from_density(0.3);
        let telomere = TelomereState::immortalized(); // Must be immortal
        let oncogenes = vec![
            OncogenicMutation::braf_v600e(),
            OncogenicMutation::kras_g12d(),
        ];
        let metabolism = MetabolicState::warburg();

        let verdict =
            evaluate_division(&size, &growth, &contact, &telomere, &oncogenes, &metabolism);
        assert_eq!(
            verdict.decision,
            DivisionDecision::Proceed,
            "Oncogenes bypass size and growth checkpoints"
        );
        assert!(verdict.oncogenic_drivers.len() >= 2);
    }

    #[test]
    fn test_telomere_triggers_senescence() {
        let size = CellSizeState::new_cell(100.0, SizeControlModel::Sizer, 100.0);
        let growth = GrowthSignal::proliferative();
        let contact = ContactInhibitionState::from_density(0.3);
        let telomere = TelomereState {
            length_kb: 2.0, // Below critical
            critical_threshold: 4.0,
            shortening_per_division: 0.05,
            telomerase_activity: 0.0,
            divisions: 200,
        };
        let metabolism = MetabolicState::normal();

        let verdict = evaluate_division(&size, &growth, &contact, &telomere, &[], &metabolism);
        assert_eq!(
            verdict.decision,
            DivisionDecision::Senescence,
            "Telomere exhaustion triggers senescence"
        );
    }

    #[test]
    fn test_normal_cell_low_hallmark_score() {
        let growth = GrowthSignal::proliferative();
        let suppressor = super::checkpoint_logic::TumorSuppressorProfile::wild_type();
        let telomere = TelomereState::young_cell();
        let metabolism = MetabolicState::normal();

        let score = compute_cancer_hallmarks(&growth, &suppressor, &telomere, &metabolism, &[]);
        assert!(!score.is_transformed, "Normal cell is not transformed");
        assert!(score.total_score < 3.0);
    }

    #[test]
    fn test_transformed_cell_high_hallmark_score() {
        let growth = GrowthSignal::proliferative();
        let suppressor = super::checkpoint_logic::TumorSuppressorProfile {
            p53: super::checkpoint_logic::TumorSuppressorStatus::Null,
            rb: super::checkpoint_logic::TumorSuppressorStatus::Null,
            p16: super::checkpoint_logic::TumorSuppressorStatus::Wild,
            brca: super::checkpoint_logic::TumorSuppressorStatus::Wild,
        };
        let telomere = TelomereState::immortalized();
        let metabolism = MetabolicState::warburg();
        let oncogenes = vec![OncogenicMutation::braf_v600e()];

        let score =
            compute_cancer_hallmarks(&growth, &suppressor, &telomere, &metabolism, &oncogenes);
        assert!(
            score.is_transformed,
            "Cell with multiple hallmarks is transformed"
        );
        assert!(score.total_score > 3.0);
    }

    #[test]
    fn test_doubling_time() {
        let t = population_doubling_time(0.1, 0.0, 0.0);
        let expected = LN_2 / 0.1;
        assert!((t - expected).abs() < 1e-6);
    }

    #[test]
    fn test_doubling_time_with_death() {
        let no_death = population_doubling_time(0.1, 0.0, 0.0);
        let with_death = population_doubling_time(0.1, 0.3, 0.0);
        assert!(
            with_death > no_death,
            "Death fraction increases doubling time"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__division_regulation.rs
