// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__neuroscience.rs bytes=17624 sha256=126322e0ba7d20dec1094428ab3a62863258ec79cfc6312fad09dcb91a0daca4
//! Neuroscience topology (Bounties 197-210)
//!
//! B-197: BDNF distribution
//! B-198: Autonomic coherence
//! B-199: Circadian clock
//! B-200: Memory consolidation
//! B-201: Grid cells
//! B-202: Microglial pruning
//! B-203: Neurovascular coupling
//! B-204: Synaptic exhaustion
//! B-205: Neural plasticity bounds
//! B-206: Blood-CSF barrier
//! B-207: Neurodegeneration spread
//! B-208: Oligodendrocyte remyelination
//! B-209: Anesthetic consciousness (Hill equation)
//! B-210: Alzheimer's cascade

use std::collections::BTreeMap;

/// B-197: BDNF distribution.
#[derive(Debug, Clone)]
pub struct NeurotrophicDistribution {
    pub factor_name: String,
    pub concentration_by_region: BTreeMap<String, f64>,
    pub healthy_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum BdnfVerdict {
    Healthy {
        min_concentration: f64,
    },
    Deficient {
        deficient_regions: usize,
        min_concentration: f64,
    },
}

pub fn bdnf_check(dist: &NeurotrophicDistribution) -> BdnfVerdict {
    let min_conc = dist
        .concentration_by_region
        .values()
        .cloned()
        .fold(f64::INFINITY, f64::min);
    let deficient = dist
        .concentration_by_region
        .values()
        .filter(|&&c| c < dist.healthy_threshold)
        .count();
    match deficient > 0 {
        true => BdnfVerdict::Deficient {
            deficient_regions: deficient,
            min_concentration: min_conc,
        },
        false => BdnfVerdict::Healthy {
            min_concentration: min_conc,
        },
    }
}

/// B-198: Autonomic coherence.
#[derive(Debug, Clone)]
pub struct AutonomicState {
    pub heart_rate_variability: f64,
    pub sympathetic_tone: f64,
    pub parasympathetic_tone: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum AutonomicVerdict {
    Coherent { ratio: f64 },
    Incoherent { ratio: f64, reason: String },
}

pub fn autonomic_coherence(state: &AutonomicState) -> AutonomicVerdict {
    let ratio = state.parasympathetic_tone / state.sympathetic_tone.max(1e-12);
    match ratio >= 1.0 && state.heart_rate_variability > 20.0 {
        true => AutonomicVerdict::Coherent { ratio },
        false => AutonomicVerdict::Incoherent {
            ratio,
            reason: match ratio < 1.0 {
                true => "Sympathetic dominance".into(),
                false => "Low HRV".into(),
            },
        },
    }
}

/// B-199: Circadian clock.
#[derive(Debug, Clone)]
pub struct CircadianState {
    pub period_hours: f64,
    pub phase_shift_hours: f64,
    pub entropy_rate: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CircadianVerdict {
    Entrained { deviation: f64 },
    Dysregulated { deviation: f64, entropy: f64 },
}

pub fn circadian_check(state: &CircadianState) -> CircadianVerdict {
    let deviation = (state.period_hours - 24.0).abs() + state.phase_shift_hours.abs();
    match deviation < 2.0 && state.entropy_rate < 0.5 {
        true => CircadianVerdict::Entrained { deviation },
        false => CircadianVerdict::Dysregulated {
            deviation,
            entropy: state.entropy_rate,
        },
    }
}

/// B-200: Memory consolidation.
#[derive(Debug, Clone)]
pub struct MemoryConsolidation {
    pub hippocampal_replay_rate: f64,
    pub synaptic_tag_strength: f64,
    pub sleep_spindle_density: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ConsolidationVerdict {
    Consolidated { efficiency: f64 },
    Failed { bottleneck: String },
}

pub fn memory_consolidation(state: &MemoryConsolidation) -> ConsolidationVerdict {
    let efficiency =
        state.hippocampal_replay_rate * state.synaptic_tag_strength * state.sleep_spindle_density;
    match efficiency > 0.5 {
        true => ConsolidationVerdict::Consolidated { efficiency },
        false => ConsolidationVerdict::Failed {
            bottleneck: match state.hippocampal_replay_rate < 0.3 {
                true => "Low hippocampal replay".into(),
                false => match state.sleep_spindle_density < 0.3 {
                    true => "Low sleep spindles".into(),
                    false => "Weak synaptic tags".into(),
                },
            },
        },
    }
}

/// B-201: Grid cells.
#[derive(Debug, Clone)]
pub struct GridCellState {
    pub grid_spacing_cm: f64,
    pub grid_orientation_deg: f64,
    pub field_count: usize,
    pub spatial_info_bits: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum GridCellVerdict {
    Coherent { hexagonality_score: f64 },
    Disrupted { hexagonality_score: f64 },
}

pub fn grid_cell_coherence(state: &GridCellState) -> GridCellVerdict {
    let hex_score = 1.0 - ((state.grid_orientation_deg % 60.0) / 30.0 - 1.0).abs();
    match hex_score > 0.7 && state.field_count >= 3 {
        true => GridCellVerdict::Coherent {
            hexagonality_score: hex_score,
        },
        false => GridCellVerdict::Disrupted {
            hexagonality_score: hex_score,
        },
    }
}

/// B-202: Microglial pruning.
#[derive(Debug, Clone)]
pub struct MicrogliaPruning {
    pub synapse_density: f64,
    pub pruning_rate: f64,
    pub inflammation_level: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PruningVerdict {
    Normal,
    ExcessivePruning { remaining_fraction: f64 },
    InsufficientPruning { excess_fraction: f64 },
}

pub fn microglia_pruning(state: &MicrogliaPruning) -> PruningVerdict {
    match state.inflammation_level > 2.0 {
        true => PruningVerdict::ExcessivePruning {
            remaining_fraction: 1.0 - state.pruning_rate,
        },
        false => match state.pruning_rate < 0.1 {
            true => PruningVerdict::InsufficientPruning {
                excess_fraction: 1.0 - state.pruning_rate,
            },
            false => PruningVerdict::Normal,
        },
    }
}

/// B-203: Neurovascular coupling.
#[derive(Debug, Clone)]
pub struct NeurovascularState {
    pub neural_activity_rate: f64,
    pub blood_flow_response: f64,
    pub coupling_delay_ms: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum NeurovascularVerdict {
    Coupled { efficiency: f64 },
    Uncoupled { deficit: f64 },
}

pub fn neurovascular_coupling(state: &NeurovascularState) -> NeurovascularVerdict {
    let efficiency = state.blood_flow_response / state.neural_activity_rate.max(1e-12);
    match efficiency > 0.8 && state.coupling_delay_ms < 500.0 {
        true => NeurovascularVerdict::Coupled { efficiency },
        false => NeurovascularVerdict::Uncoupled {
            deficit: 1.0 - efficiency.min(1.0),
        },
    }
}

/// B-204: Synaptic exhaustion.
#[derive(Debug, Clone)]
pub struct SynapticState {
    pub vesicle_pool_fraction: f64,
    pub release_probability: f64,
    pub refractory_period_ms: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SynapticVerdict {
    Functional { headroom: f64 },
    Exhausted { deficit: f64 },
}

pub fn synaptic_exhaustion(state: &SynapticState) -> SynapticVerdict {
    let headroom = state.vesicle_pool_fraction * (1.0 - state.release_probability);
    match headroom > 0.2 {
        true => SynapticVerdict::Functional { headroom },
        false => SynapticVerdict::Exhausted {
            deficit: 0.2 - headroom,
        },
    }
}

/// B-205: Neural plasticity bounds.
#[derive(Debug, Clone)]
pub struct PlasticityState {
    pub ltp_magnitude: f64,
    pub ltd_magnitude: f64,
    pub metaplasticity_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PlasticityVerdict {
    WithinBounds { bcm_ratio: f64 },
    Saturated { direction: String },
}

pub fn plasticity_bounds(state: &PlasticityState) -> PlasticityVerdict {
    let bcm_ratio = state.ltp_magnitude / state.ltd_magnitude.max(1e-12);
    match bcm_ratio > state.metaplasticity_threshold {
        true => PlasticityVerdict::Saturated {
            direction: "LTP-saturated".into(),
        },
        false => match bcm_ratio < 1.0 / state.metaplasticity_threshold {
            true => PlasticityVerdict::Saturated {
                direction: "LTD-saturated".into(),
            },
            false => PlasticityVerdict::WithinBounds { bcm_ratio },
        },
    }
}

/// B-206: Blood-CSF barrier.
#[derive(Debug, Clone)]
pub struct BcsfbState {
    pub permeability_coefficient: f64,
    pub tight_junction_integrity: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum BcsfbVerdict {
    Intact { integrity: f64 },
    Compromised { leak_ratio: f64 },
}

pub fn bcsfb_check(state: &BcsfbState) -> BcsfbVerdict {
    match state.tight_junction_integrity > 0.8 && state.permeability_coefficient < 0.1 {
        true => BcsfbVerdict::Intact {
            integrity: state.tight_junction_integrity,
        },
        false => BcsfbVerdict::Compromised {
            leak_ratio: state.permeability_coefficient / state.tight_junction_integrity.max(1e-12),
        },
    }
}

/// B-207: Neurodegeneration spread.
#[derive(Debug, Clone)]
pub struct NeurodegState {
    pub misfolded_protein_load: BTreeMap<String, f64>,
    pub connectivity_weights: BTreeMap<(String, String), f64>,
    pub spread_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum NeurodegVerdict {
    Contained {
        max_load: f64,
    },
    Spreading {
        affected_regions: usize,
        max_load: f64,
    },
}

pub fn neurodegeneration_spread(state: &NeurodegState) -> NeurodegVerdict {
    let max_load = state
        .misfolded_protein_load
        .values()
        .cloned()
        .fold(0.0_f64, f64::max);
    let affected = state
        .misfolded_protein_load
        .values()
        .filter(|&&v| v > state.spread_threshold)
        .count();
    match affected <= 1 {
        true => NeurodegVerdict::Contained { max_load },
        false => NeurodegVerdict::Spreading {
            affected_regions: affected,
            max_load,
        },
    }
}

/// B-208: Oligodendrocyte remyelination.
#[derive(Debug, Clone)]
pub struct RemyelinationState {
    pub demyelinated_fraction: f64,
    pub opc_density: f64,
    pub remyelination_rate: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum RemyelinationVerdict {
    Recovering { projected_time: f64 },
    Stalled { deficit: f64 },
}

pub fn remyelination_check(state: &RemyelinationState) -> RemyelinationVerdict {
    let net_rate = state.remyelination_rate * state.opc_density;
    match net_rate > 0.01 {
        true => RemyelinationVerdict::Recovering {
            projected_time: state.demyelinated_fraction / net_rate,
        },
        false => RemyelinationVerdict::Stalled {
            deficit: state.demyelinated_fraction,
        },
    }
}

/// B-209: Anesthetic consciousness (Hill equation).
#[derive(Debug, Clone)]
pub struct AnestheticState {
    pub drug_concentration: f64,
    pub ec50: f64,
    pub hill_coefficient: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ConsciousnessVerdict {
    Conscious { suppression: f64 },
    Unconscious { suppression: f64 },
}

pub fn anesthetic_consciousness(state: &AnestheticState) -> ConsciousnessVerdict {
    let cn = state.drug_concentration.powf(state.hill_coefficient);
    let ec50n = state.ec50.powf(state.hill_coefficient);
    let suppression = cn / (ec50n + cn);
    match suppression < 0.5 {
        true => ConsciousnessVerdict::Conscious { suppression },
        false => ConsciousnessVerdict::Unconscious { suppression },
    }
}

/// B-210: Alzheimer's cascade.
#[derive(Debug, Clone)]
pub struct AlzheimerState {
    pub amyloid_beta_load: f64,
    pub tau_tangle_density: f64,
    pub synaptic_loss_fraction: f64,
    pub reversibility_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum AlzheimerVerdict {
    Reversible { margin: f64 },
    Irreversible { excess: f64 },
}

pub fn alzheimer_check(state: &AlzheimerState) -> AlzheimerVerdict {
    let cascade = state.amyloid_beta_load + state.tau_tangle_density + state.synaptic_loss_fraction;
    match cascade < state.reversibility_threshold {
        true => AlzheimerVerdict::Reversible {
            margin: state.reversibility_threshold - cascade,
        },
        false => AlzheimerVerdict::Irreversible {
            excess: cascade - state.reversibility_threshold,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bdnf_deficient() {
        let dist = NeurotrophicDistribution {
            factor_name: "BDNF".into(),
            concentration_by_region: [
                ("hippocampus".into(), 5.0),
                ("cortex".into(), 2.0),
                ("cerebellum".into(), 0.3),
            ]
            .into_iter()
            .collect(),
            healthy_threshold: 1.0,
        };
        match bdnf_check(&dist) {
            BdnfVerdict::Deficient {
                deficient_regions, ..
            } => {
                assert_eq!(deficient_regions, 1);
            }
            other => panic!("Expected Deficient, got {:?}", other),
        }
    }

    #[test]
    fn test_autonomic_coherent() {
        let state = AutonomicState {
            heart_rate_variability: 50.0,
            sympathetic_tone: 3.0,
            parasympathetic_tone: 5.0,
        };
        assert!(matches!(
            autonomic_coherence(&state),
            AutonomicVerdict::Coherent { .. }
        ));
    }

    #[test]
    fn test_circadian_entrained() {
        let state = CircadianState {
            period_hours: 24.2,
            phase_shift_hours: 0.5,
            entropy_rate: 0.1,
        };
        assert!(matches!(
            circadian_check(&state),
            CircadianVerdict::Entrained { .. }
        ));
    }

    #[test]
    fn test_memory_consolidation() {
        let state = MemoryConsolidation {
            hippocampal_replay_rate: 0.8,
            synaptic_tag_strength: 0.9,
            sleep_spindle_density: 0.85,
        };
        assert!(matches!(
            memory_consolidation(&state),
            ConsolidationVerdict::Consolidated { .. }
        ));
    }

    #[test]
    fn test_grid_cell_hexagonality() {
        let state = GridCellState {
            grid_spacing_cm: 40.0,
            grid_orientation_deg: 7.5,
            field_count: 6,
            spatial_info_bits: 2.5,
        };
        assert!(matches!(
            grid_cell_coherence(&state),
            GridCellVerdict::Coherent { .. }
        ));
    }

    #[test]
    fn test_anesthetic_hill_equation() {
        let awake = AnestheticState {
            drug_concentration: 0.3,
            ec50: 1.0,
            hill_coefficient: 3.0,
        };
        assert!(matches!(
            anesthetic_consciousness(&awake),
            ConsciousnessVerdict::Conscious { .. }
        ));
        let deep = AnestheticState {
            drug_concentration: 2.0,
            ec50: 1.0,
            hill_coefficient: 3.0,
        };
        assert!(matches!(
            anesthetic_consciousness(&deep),
            ConsciousnessVerdict::Unconscious { .. }
        ));
    }

    #[test]
    fn test_alzheimer_reversibility() {
        let early = AlzheimerState {
            amyloid_beta_load: 0.2,
            tau_tangle_density: 0.1,
            synaptic_loss_fraction: 0.05,
            reversibility_threshold: 1.0,
        };
        assert!(matches!(
            alzheimer_check(&early),
            AlzheimerVerdict::Reversible { .. }
        ));
        let late = AlzheimerState {
            amyloid_beta_load: 0.8,
            tau_tangle_density: 0.5,
            synaptic_loss_fraction: 0.4,
            reversibility_threshold: 1.0,
        };
        assert!(matches!(
            alzheimer_check(&late),
            AlzheimerVerdict::Irreversible { .. }
        ));
    }

    #[test]
    fn test_neurovascular_coupled() {
        let state = NeurovascularState {
            neural_activity_rate: 10.0,
            blood_flow_response: 9.0,
            coupling_delay_ms: 200.0,
        };
        assert!(matches!(
            neurovascular_coupling(&state),
            NeurovascularVerdict::Coupled { .. }
        ));
    }

    #[test]
    fn test_synaptic_functional() {
        let state = SynapticState {
            vesicle_pool_fraction: 0.8,
            release_probability: 0.3,
            refractory_period_ms: 2.0,
        };
        assert!(matches!(
            synaptic_exhaustion(&state),
            SynapticVerdict::Functional { .. }
        ));
    }

    #[test]
    fn test_neurodegeneration_spreading() {
        let state = NeurodegState {
            misfolded_protein_load: [
                ("hippocampus".into(), 0.9),
                ("cortex".into(), 0.6),
                ("brainstem".into(), 0.1),
            ]
            .into_iter()
            .collect(),
            connectivity_weights: BTreeMap::new(),
            spread_threshold: 0.5,
        };
        match neurodegeneration_spread(&state) {
            NeurodegVerdict::Spreading {
                affected_regions, ..
            } => {
                assert_eq!(affected_regions, 2);
            }
            other => panic!("Expected Spreading, got {:?}", other),
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__neuroscience.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__neuroscience.rs bytes=16609 sha256=db52bcdffef9ee391f51df526f17a2db238e89d1a894503c63b82c1df3549d32

use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct NeurotrophicDistribution {
    pub factor_name: String,
    pub concentration_by_region: BTreeMap<String, f64>,
    pub healthy_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum BdnfVerdict {
    Healthy {
        min_concentration: f64,
    },
    Deficient {
        deficient_regions: usize,
        min_concentration: f64,
    },
}

pub fn bdnf_check(dist: &NeurotrophicDistribution) -> BdnfVerdict {
    let min_conc = dist
        .concentration_by_region
        .values()
        .cloned()
        .fold(f64::INFINITY, f64::min);
    let deficient = dist
        .concentration_by_region
        .values()
        .filter(|&&c| c < dist.healthy_threshold)
        .count();
    match deficient > 0 {
        true => BdnfVerdict::Deficient {
            deficient_regions: deficient,
            min_concentration: min_conc,
        },
        false => BdnfVerdict::Healthy {
            min_concentration: min_conc,
        },
    }
}

#[derive(Debug, Clone)]
pub struct AutonomicState {
    pub heart_rate_variability: f64,
    pub sympathetic_tone: f64,
    pub parasympathetic_tone: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum AutonomicVerdict {
    Coherent { ratio: f64 },
    Incoherent { ratio: f64, reason: String },
}

pub fn autonomic_coherence(state: &AutonomicState) -> AutonomicVerdict {
    let ratio = state.parasympathetic_tone / state.sympathetic_tone.max(1e-12);
    match ratio >= 1.0 && state.heart_rate_variability > 20.0 {
        true => AutonomicVerdict::Coherent { ratio },
        false => AutonomicVerdict::Incoherent {
            ratio,
            reason: match ratio < 1.0 {
                true => "Sympathetic dominance".into(),
                false => "Low HRV".into(),
            },
        },
    }
}

#[derive(Debug, Clone)]
pub struct CircadianState {
    pub period_hours: f64,
    pub phase_shift_hours: f64,
    pub entropy_rate: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CircadianVerdict {
    Entrained { deviation: f64 },
    Dysregulated { deviation: f64, entropy: f64 },
}

pub fn circadian_check(state: &CircadianState) -> CircadianVerdict {
    let deviation = (state.period_hours - 24.0).abs() + state.phase_shift_hours.abs();
    match deviation < 2.0 && state.entropy_rate < 0.5 {
        true => CircadianVerdict::Entrained { deviation },
        false => CircadianVerdict::Dysregulated {
            deviation,
            entropy: state.entropy_rate,
        },
    }
}

#[derive(Debug, Clone)]
pub struct MemoryConsolidation {
    pub hippocampal_replay_rate: f64,
    pub synaptic_tag_strength: f64,
    pub sleep_spindle_density: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ConsolidationVerdict {
    Consolidated { efficiency: f64 },
    Failed { bottleneck: String },
}

pub fn memory_consolidation(state: &MemoryConsolidation) -> ConsolidationVerdict {
    let efficiency =
        state.hippocampal_replay_rate * state.synaptic_tag_strength * state.sleep_spindle_density;
    match efficiency > 0.5 {
        true => ConsolidationVerdict::Consolidated { efficiency },
        false => ConsolidationVerdict::Failed {
            bottleneck: match state.hippocampal_replay_rate < 0.3 {
                true => "Low hippocampal replay".into(),
                false => match state.sleep_spindle_density < 0.3 {
                    true => "Low sleep spindles".into(),
                    false => "Weak synaptic tags".into(),
                },
            },
        },
    }
}

#[derive(Debug, Clone)]
pub struct GridCellState {
    pub grid_spacing_cm: f64,
    pub grid_orientation_deg: f64,
    pub field_count: usize,
    pub spatial_info_bits: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum GridCellVerdict {
    Coherent { hexagonality_score: f64 },
    Disrupted { hexagonality_score: f64 },
}

pub fn grid_cell_coherence(state: &GridCellState) -> GridCellVerdict {
    let hex_score = 1.0 - ((state.grid_orientation_deg % 60.0) / 30.0 - 1.0).abs();
    match hex_score > 0.7 && state.field_count >= 3 {
        true => GridCellVerdict::Coherent {
            hexagonality_score: hex_score,
        },
        false => GridCellVerdict::Disrupted {
            hexagonality_score: hex_score,
        },
    }
}

#[derive(Debug, Clone)]
pub struct MicrogliaPruning {
    pub synapse_density: f64,
    pub pruning_rate: f64,
    pub inflammation_level: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PruningVerdict {
    Normal,
    ExcessivePruning { remaining_fraction: f64 },
    InsufficientPruning { excess_fraction: f64 },
}

pub fn microglia_pruning(state: &MicrogliaPruning) -> PruningVerdict {
    match state.inflammation_level > 2.0 {
        true => PruningVerdict::ExcessivePruning {
            remaining_fraction: 1.0 - state.pruning_rate,
        },
        false => match state.pruning_rate < 0.1 {
            true => PruningVerdict::InsufficientPruning {
                excess_fraction: 1.0 - state.pruning_rate,
            },
            false => PruningVerdict::Normal,
        },
    }
}

#[derive(Debug, Clone)]
pub struct NeurovascularState {
    pub neural_activity_rate: f64,
    pub blood_flow_response: f64,
    pub coupling_delay_ms: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum NeurovascularVerdict {
    Coupled { efficiency: f64 },
    Uncoupled { deficit: f64 },
}

pub fn neurovascular_coupling(state: &NeurovascularState) -> NeurovascularVerdict {
    let efficiency = state.blood_flow_response / state.neural_activity_rate.max(1e-12);
    match efficiency > 0.8 && state.coupling_delay_ms < 500.0 {
        true => NeurovascularVerdict::Coupled { efficiency },
        false => NeurovascularVerdict::Uncoupled {
            deficit: 1.0 - efficiency.min(1.0),
        },
    }
}

#[derive(Debug, Clone)]
pub struct SynapticState {
    pub vesicle_pool_fraction: f64,
    pub release_probability: f64,
    pub refractory_period_ms: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SynapticVerdict {
    Functional { headroom: f64 },
    Exhausted { deficit: f64 },
}

pub fn synaptic_exhaustion(state: &SynapticState) -> SynapticVerdict {
    let headroom = state.vesicle_pool_fraction * (1.0 - state.release_probability);
    match headroom > 0.2 {
        true => SynapticVerdict::Functional { headroom },
        false => SynapticVerdict::Exhausted {
            deficit: 0.2 - headroom,
        },
    }
}

#[derive(Debug, Clone)]
pub struct PlasticityState {
    pub ltp_magnitude: f64,
    pub ltd_magnitude: f64,
    pub metaplasticity_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PlasticityVerdict {
    WithinBounds { bcm_ratio: f64 },
    Saturated { direction: String },
}

pub fn plasticity_bounds(state: &PlasticityState) -> PlasticityVerdict {
    let bcm_ratio = state.ltp_magnitude / state.ltd_magnitude.max(1e-12);
    match bcm_ratio > state.metaplasticity_threshold {
        true => PlasticityVerdict::Saturated {
            direction: "LTP-saturated".into(),
        },
        false => match bcm_ratio < 1.0 / state.metaplasticity_threshold {
            true => PlasticityVerdict::Saturated {
                direction: "LTD-saturated".into(),
            },
            false => PlasticityVerdict::WithinBounds { bcm_ratio },
        },
    }
}

#[derive(Debug, Clone)]
pub struct BcsfbState {
    pub permeability_coefficient: f64,
    pub tight_junction_integrity: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum BcsfbVerdict {
    Intact { integrity: f64 },
    Compromised { leak_ratio: f64 },
}

pub fn bcsfb_check(state: &BcsfbState) -> BcsfbVerdict {
    match state.tight_junction_integrity > 0.8 && state.permeability_coefficient < 0.1 {
        true => BcsfbVerdict::Intact {
            integrity: state.tight_junction_integrity,
        },
        false => BcsfbVerdict::Compromised {
            leak_ratio: state.permeability_coefficient / state.tight_junction_integrity.max(1e-12),
        },
    }
}

#[derive(Debug, Clone)]
pub struct NeurodegState {
    pub misfolded_protein_load: BTreeMap<String, f64>,
    pub connectivity_weights: BTreeMap<(String, String), f64>,
    pub spread_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum NeurodegVerdict {
    Contained {
        max_load: f64,
    },
    Spreading {
        affected_regions: usize,
        max_load: f64,
    },
}

pub fn neurodegeneration_spread(state: &NeurodegState) -> NeurodegVerdict {
    let max_load = state
        .misfolded_protein_load
        .values()
        .cloned()
        .fold(0.0_f64, f64::max);
    let affected = state
        .misfolded_protein_load
        .values()
        .filter(|&&v| v > state.spread_threshold)
        .count();
    match affected <= 1 {
        true => NeurodegVerdict::Contained { max_load },
        false => NeurodegVerdict::Spreading {
            affected_regions: affected,
            max_load,
        },
    }
}

#[derive(Debug, Clone)]
pub struct RemyelinationState {
    pub demyelinated_fraction: f64,
    pub opc_density: f64,
    pub remyelination_rate: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum RemyelinationVerdict {
    Recovering { projected_time: f64 },
    Stalled { deficit: f64 },
}

pub fn remyelination_check(state: &RemyelinationState) -> RemyelinationVerdict {
    let net_rate = state.remyelination_rate * state.opc_density;
    match net_rate > 0.01 {
        true => RemyelinationVerdict::Recovering {
            projected_time: state.demyelinated_fraction / net_rate,
        },
        false => RemyelinationVerdict::Stalled {
            deficit: state.demyelinated_fraction,
        },
    }
}

#[derive(Debug, Clone)]
pub struct AnestheticState {
    pub drug_concentration: f64,
    pub ec50: f64,
    pub hill_coefficient: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ConsciousnessVerdict {
    Conscious { suppression: f64 },
    Unconscious { suppression: f64 },
}

pub fn anesthetic_consciousness(state: &AnestheticState) -> ConsciousnessVerdict {
    let cn = state.drug_concentration.powf(state.hill_coefficient);
    let ec50n = state.ec50.powf(state.hill_coefficient);
    let suppression = cn / (ec50n + cn);
    match suppression < 0.5 {
        true => ConsciousnessVerdict::Conscious { suppression },
        false => ConsciousnessVerdict::Unconscious { suppression },
    }
}

#[derive(Debug, Clone)]
pub struct AlzheimerState {
    pub amyloid_beta_load: f64,
    pub tau_tangle_density: f64,
    pub synaptic_loss_fraction: f64,
    pub reversibility_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum AlzheimerVerdict {
    Reversible { margin: f64 },
    Irreversible { excess: f64 },
}

pub fn alzheimer_check(state: &AlzheimerState) -> AlzheimerVerdict {
    let cascade = state.amyloid_beta_load + state.tau_tangle_density + state.synaptic_loss_fraction;
    match cascade < state.reversibility_threshold {
        true => AlzheimerVerdict::Reversible {
            margin: state.reversibility_threshold - cascade,
        },
        false => AlzheimerVerdict::Irreversible {
            excess: cascade - state.reversibility_threshold,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bdnf_deficient() {
        let dist = NeurotrophicDistribution {
            factor_name: "BDNF".into(),
            concentration_by_region: [
                ("hippocampus".into(), 5.0),
                ("cortex".into(), 2.0),
                ("cerebellum".into(), 0.3),
            ]
            .into_iter()
            .collect(),
            healthy_threshold: 1.0,
        };
        match bdnf_check(&dist) {
            BdnfVerdict::Deficient {
                deficient_regions, ..
            } => {
                assert_eq!(deficient_regions, 1);
            }
            other => panic!("Expected Deficient, got {:?}", other),
        }
    }

    #[test]
    fn test_autonomic_coherent() {
        let state = AutonomicState {
            heart_rate_variability: 50.0,
            sympathetic_tone: 3.0,
            parasympathetic_tone: 5.0,
        };
        assert!(matches!(
            autonomic_coherence(&state),
            AutonomicVerdict::Coherent { .. }
        ));
    }

    #[test]
    fn test_circadian_entrained() {
        let state = CircadianState {
            period_hours: 24.2,
            phase_shift_hours: 0.5,
            entropy_rate: 0.1,
        };
        assert!(matches!(
            circadian_check(&state),
            CircadianVerdict::Entrained { .. }
        ));
    }

    #[test]
    fn test_memory_consolidation() {
        let state = MemoryConsolidation {
            hippocampal_replay_rate: 0.8,
            synaptic_tag_strength: 0.9,
            sleep_spindle_density: 0.85,
        };
        assert!(matches!(
            memory_consolidation(&state),
            ConsolidationVerdict::Consolidated { .. }
        ));
    }

    #[test]
    fn test_grid_cell_hexagonality() {
        let state = GridCellState {
            grid_spacing_cm: 40.0,
            grid_orientation_deg: 7.5,
            field_count: 6,
            spatial_info_bits: 2.5,
        };
        assert!(matches!(
            grid_cell_coherence(&state),
            GridCellVerdict::Coherent { .. }
        ));
    }

    #[test]
    fn test_anesthetic_hill_equation() {
        let awake = AnestheticState {
            drug_concentration: 0.3,
            ec50: 1.0,
            hill_coefficient: 3.0,
        };
        assert!(matches!(
            anesthetic_consciousness(&awake),
            ConsciousnessVerdict::Conscious { .. }
        ));
        let deep = AnestheticState {
            drug_concentration: 2.0,
            ec50: 1.0,
            hill_coefficient: 3.0,
        };
        assert!(matches!(
            anesthetic_consciousness(&deep),
            ConsciousnessVerdict::Unconscious { .. }
        ));
    }

    #[test]
    fn test_alzheimer_reversibility() {
        let early = AlzheimerState {
            amyloid_beta_load: 0.2,
            tau_tangle_density: 0.1,
            synaptic_loss_fraction: 0.05,
            reversibility_threshold: 1.0,
        };
        assert!(matches!(
            alzheimer_check(&early),
            AlzheimerVerdict::Reversible { .. }
        ));
        let late = AlzheimerState {
            amyloid_beta_load: 0.8,
            tau_tangle_density: 0.5,
            synaptic_loss_fraction: 0.4,
            reversibility_threshold: 1.0,
        };
        assert!(matches!(
            alzheimer_check(&late),
            AlzheimerVerdict::Irreversible { .. }
        ));
    }

    #[test]
    fn test_neurovascular_coupled() {
        let state = NeurovascularState {
            neural_activity_rate: 10.0,
            blood_flow_response: 9.0,
            coupling_delay_ms: 200.0,
        };
        assert!(matches!(
            neurovascular_coupling(&state),
            NeurovascularVerdict::Coupled { .. }
        ));
    }

    #[test]
    fn test_synaptic_functional() {
        let state = SynapticState {
            vesicle_pool_fraction: 0.8,
            release_probability: 0.3,
            refractory_period_ms: 2.0,
        };
        assert!(matches!(
            synaptic_exhaustion(&state),
            SynapticVerdict::Functional { .. }
        ));
    }

    #[test]
    fn test_neurodegeneration_spreading() {
        let state = NeurodegState {
            misfolded_protein_load: [
                ("hippocampus".into(), 0.9),
                ("cortex".into(), 0.6),
                ("brainstem".into(), 0.1),
            ]
            .into_iter()
            .collect(),
            connectivity_weights: BTreeMap::new(),
            spread_threshold: 0.5,
        };
        match neurodegeneration_spread(&state) {
            NeurodegVerdict::Spreading {
                affected_regions, ..
            } => {
                assert_eq!(affected_regions, 2);
            }
            other => panic!("Expected Spreading, got {:?}", other),
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__neuroscience.rs
