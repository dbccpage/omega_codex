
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
