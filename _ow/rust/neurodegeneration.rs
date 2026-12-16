// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__neurodegeneration.rs bytes=23305 sha256=5e905ae2007d0c13ffd4f0ea0bfda9739c5c83edea3473239f2322f4736fac1c
//! --- yaml
//! title: neurodegeneration_topology
//! file_name: neurodegeneration.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l176/neurodegeneration.rs
//! lambda: L176
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Topological Neurology
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounties 186–196: Neurology & Neurodegeneration Topology
//!
//! This module formalizes 11 bounties from the Neurology/Neurodegeneration
//! subsystem as topological obstruction problems. Each neurological disease
//! mechanism is modeled as a presheaf on the neural site whose H¹ obstruction
//! encodes the pathological limit preventing normal function.
//!
//! ## Unified Framework
//!
//! The neural tissue is a topological space $\mathcal{N}$ with:
//! - **Neurons:** 0-cells (nodes) with firing states
//! - **Axonal connections:** 1-cells (edges) carrying signals
//! - **Glial support:** Background sheaf maintaining homeostasis
//! - **Cerebrospinal fluid:** Ambient medium enabling global communication
//!
//! Each neurodegenerative disease introduces a topological defect:
//! protein misfolding breaks local sections, demyelination tears 1-cells,
//! and excitotoxicity overloads the presheaf stalks.

// ============================================================================
// Core Types
// ============================================================================

/// A neural region.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NeuralRegion {
    Cortex,
    Hippocampus,
    Substantia_Nigra,
    WhiteMatter,
    Brainstem,
    Cerebellum,
    SpinalCord,
}

/// A protein folding state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FoldingState {
    /// Correctly folded (native conformation). Section is valid.
    Native,
    /// Misfolded (pathological conformation). H¹ tear.
    Misfolded,
    /// Aggregated (amyloid, Lewy body, etc.). Irreversible H¹.
    Aggregated,
}

/// The obstruction verdict for a neurological process.
#[derive(Debug, Clone)]
pub struct NeuroObstructionVerdict {
    pub bounty_id: usize,
    pub name: String,
    pub region: NeuralRegion,
    pub h1_obstruction: f64,
    pub reversible: bool,
    pub critical_threshold: f64,
}

// ============================================================================
// Bounty 186: Alzheimer's — Amyloid Plaque as Topological Folding Error
// ============================================================================

/// **Theorem (B186):**
/// Amyloid-β (Aβ) plaques are topological folding errors: the native
/// α-helix → pathological β-sheet transition increases Betti-1 number
/// (creating loops in the protein backbone graph) and produces
/// insoluble aggregates that block synaptic sections.
///
/// **Obstruction:** The critical Aβ42/Aβ40 ratio determines nucleation.
/// Above the critical concentration $[A\beta]_{crit}$, oligomers form
/// and seed further misfolding (prion-like templating).
/// H¹ = fraction of synaptic sections blocked.
pub fn alzheimers_amyloid_obstruction(
    abeta42_40_ratio: f64, // Aβ42/Aβ40 ratio (pathological > 0.1)
    critical_ratio: f64,
    plaque_load_percent: f64, // % of hippocampal volume covered
) -> NeuroObstructionVerdict {
    let nucleation_h1 = match abeta42_40_ratio > critical_ratio {
        true => ((abeta42_40_ratio - critical_ratio) / abeta42_40_ratio).min(1.0),
        false => 0.0,
    };
    let plaque_h1 = (plaque_load_percent / 100.0).min(1.0);
    let h1 = nucleation_h1.max(plaque_h1);

    NeuroObstructionVerdict {
        bounty_id: 186,
        name: "Amyloid Plaque Folding Error".into(),
        region: NeuralRegion::Hippocampus,
        h1_obstruction: h1,
        reversible: plaque_load_percent < 5.0,
        critical_threshold: critical_ratio,
    }
}

// ============================================================================
// Bounty 187: Parkinson's — Lewy Body Accumulation Limits
// ============================================================================

/// **Theorem (B187):**
/// α-synuclein misfolding and Lewy body formation in the substantia nigra
/// destroys dopaminergic neurons. The Braak staging system maps the
/// spatial progression as a topological invasion front.
///
/// **Obstruction:** Lewy body density $\rho_{LB}$ in the substantia nigra
/// correlates with dopaminergic neuron loss. Motor symptoms appear when
/// ~60-80% of dopaminergic neurons are lost.
/// H¹ = fraction of dopaminergic neurons destroyed.
pub fn parkinsons_lewy_body_limits(
    dopaminergic_loss_percent: f64,
    braak_stage: usize, // 1-6, progression through brain regions
) -> NeuroObstructionVerdict {
    let stage_weight = (braak_stage as f64 / 6.0).min(1.0);
    let neuronal_h1 = (dopaminergic_loss_percent / 100.0).min(1.0);
    let h1 = neuronal_h1.max(stage_weight);

    NeuroObstructionVerdict {
        bounty_id: 187,
        name: "Lewy Body Accumulation Limit".into(),
        region: NeuralRegion::Substantia_Nigra,
        h1_obstruction: h1,
        reversible: braak_stage <= 2,
        critical_threshold: 60.0, // Motor symptom threshold
    }
}

// ============================================================================
// Bounty 188: Multiple Sclerosis — Myelin Sheath Coherence
// ============================================================================

/// **Theorem (B188):**
/// MS demyelination is a 1-cell tear: the myelin sheath wrapping
/// axons is a covering space, and demyelination removes sections
/// of this covering, breaking signal conduction.
///
/// **Obstruction:** The conduction velocity $v$ along an axon is
/// proportional to the myelin integrity:
///   $v = v_{max} \cdot \prod_{i} (1 - d_i)$
/// where $d_i \in [0,1]$ is the demyelination fraction at node of Ranvier i.
/// H¹ = fraction of axonal covering space that is torn.
pub fn ms_myelin_coherence(
    demyelination_fractions: &[f64], // Fraction demyelinated at each node
) -> NeuroObstructionVerdict {
    let total_integrity: f64 = demyelination_fractions
        .iter()
        .map(|&d| 1.0 - d.clamp(0.0, 1.0))
        .fold(1.0_f64, |acc, i| acc * i);

    let h1 = 1.0 - total_integrity;

    NeuroObstructionVerdict {
        bounty_id: 188,
        name: "Myelin Sheath Coherence".into(),
        region: NeuralRegion::WhiteMatter,
        h1_obstruction: h1,
        reversible: h1 < 0.3, // Remyelination possible below 30% damage
        critical_threshold: 0.5,
    }
}

// ============================================================================
// Bounty 189: Prion Disease Spread Vectors — Cohomological Bounds
// ============================================================================

/// **Theorem (B189):**
/// Prion diseases (CJD, BSE) spread via template-directed misfolding:
/// $PrP^C + PrP^{Sc} \to 2 \cdot PrP^{Sc}$. This is an autocatalytic
/// reaction on the protein presheaf.
///
/// **Obstruction:** The basic reproduction number $R_0^{prion}$ of
/// the prion conversion process determines spread:
///   $R_0 = \frac{k_{conv} \cdot [PrP^C]}{k_{clear}}$
/// H¹ > 0 when $R_0 > 1$ (exponential prion accumulation).
pub fn prion_spread_bound(
    conversion_rate: f64,
    prpc_concentration: f64,
    clearance_rate: f64,
) -> NeuroObstructionVerdict {
    let r0 = match clearance_rate > f64::EPSILON {
        true => conversion_rate * prpc_concentration / clearance_rate,
        false => f64::INFINITY,
    };
    let h1 = match r0 > 1.0 {
        true => (r0 - 1.0).min(10.0) / 10.0,
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 189,
        name: "Prion Spread Cohomological Bound".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: false,       // Prion diseases are universally fatal
        critical_threshold: 1.0, // R₀ = 1 is the critical boundary
    }
}

// ============================================================================
// Bounty 190: Neuron Firing Synchronization Limits (Brain Arrhythmia)
// ============================================================================

/// **Theorem (B190):**
/// Pathological neuronal synchronization (as in epilepsy) is a phase
/// transition in the neural network graph. The Kuramoto model gives
/// the critical coupling strength $K_c$ for synchronization onset:
///
///   $K_c = \frac{2}{\pi \cdot g(0)}$
///
/// where $g(0)$ is the natural frequency distribution at zero detuning.
///
/// **Obstruction:** Above $K_c$, neurons lock into pathological synchrony
/// (seizure). Below $K_c$, desynchronized firing is maintained (normal).
/// H¹ > 0 in the synchronized (pathological) regime.
pub fn neuron_synchronization_limit(
    coupling_strength: f64,
    frequency_distribution_at_zero: f64,
) -> NeuroObstructionVerdict {
    let k_critical = match frequency_distribution_at_zero > f64::EPSILON {
        true => 2.0 / (std::f64::consts::PI * frequency_distribution_at_zero),
        false => f64::INFINITY,
    };
    let h1 = match coupling_strength > k_critical {
        true => ((coupling_strength - k_critical) / coupling_strength).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 190,
        name: "Neuron Firing Synchronization Limit".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: true, // Anti-epileptic drugs can reduce coupling
        critical_threshold: k_critical,
    }
}

// ============================================================================
// Bounty 191: Neuroinflammation Cytokine Topology
// ============================================================================

/// **Theorem (B191):**
/// Neuroinflammation is mediated by cytokine networks (TNF-α, IL-1β,
/// IL-6, IFN-γ). The cytokine graph has a topology where:
/// - Pro-inflammatory cytokines form positive feedback loops (β₁ > 0)
/// - Anti-inflammatory cytokines (IL-10, TGF-β) damp the loops
///
/// **Obstruction:** When the pro-inflammatory loop gain exceeds
/// the anti-inflammatory damping, the system enters a self-amplifying
/// inflammatory cascade (cytokine storm). H¹ > 0 measures the
/// undamped loop gain.
pub fn neuroinflammation_cytokine_limit(
    pro_inflammatory_gain: f64,  // TNF-α + IL-1β + IL-6 + IFN-γ
    anti_inflammatory_gain: f64, // IL-10 + TGF-β
) -> NeuroObstructionVerdict {
    let net_gain = pro_inflammatory_gain - anti_inflammatory_gain;
    let h1 = match net_gain > 0.0 {
        true => (net_gain / pro_inflammatory_gain.max(f64::EPSILON)).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 191,
        name: "Neuroinflammation Cytokine Limit".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: true, // Anti-inflammatory therapy exists
        critical_threshold: anti_inflammatory_gain,
    }
}

// ============================================================================
// Bounty 192: Neural Stem Cell Regeneration Boundaries
// ============================================================================

/// **Theorem (B192):**
/// Adult neural stem cell (NSC) regeneration is limited to the
/// subventricular zone (SVZ) and hippocampal dentate gyrus.
///
/// **Obstruction:** The regenerative capacity $R_{NSC}$ is bounded by:
/// 1. Niche factor availability (EGF, FGF, Notch signaling)
/// 2. Inhibitory factors from the injury site (chondroitin sulfate
///    proteoglycans, Nogo-A)
/// 3. Age-related decline in NSC division rate
///
/// H¹ measures the combined inhibitory barrier.
pub fn neural_stem_cell_boundary(
    niche_factor_strength: f64, // 0-1, normalized
    inhibitory_factor_strength: f64,
    age_decline_factor: f64, // 0-1, 1 = young, 0 = old
) -> NeuroObstructionVerdict {
    let regenerative_potential = niche_factor_strength * age_decline_factor;
    let h1 = match inhibitory_factor_strength > regenerative_potential {
        true => ((inhibitory_factor_strength - regenerative_potential)
            / inhibitory_factor_strength.max(f64::EPSILON))
        .min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 192,
        name: "Neural Stem Cell Regeneration Boundary".into(),
        region: NeuralRegion::Hippocampus,
        h1_obstruction: h1,
        reversible: age_decline_factor > 0.5,
        critical_threshold: inhibitory_factor_strength,
    }
}

// ============================================================================
// Bounty 193: Glial Scar as Irreversible Topos Boundary
// ============================================================================

/// **Theorem (B193):**
/// The glial scar formed after CNS injury is a strictly irreversible
/// topological boundary. Reactive astrocytes create a physical and
/// biochemical barrier (CSPGs, tenascin-C) that permanently blocks
/// axonal regrowth.
///
/// **Obstruction:** The scar is modeled as a closed set in the neural
/// manifold. Its complement (the accessible region) is open, and the
/// boundary ∂(scar) is the obstruction to axonal section extension.
///
/// Unlike most obstructions, this one is β₀-type: the scar disconnects
/// the neural graph (β₀ increases, connected components split).
pub fn glial_scar_boundary(
    scar_thickness_mm: f64,
    cspg_concentration: f64, // Chondroitin sulfate proteoglycan level
    chondroitinase_applied: bool,
) -> NeuroObstructionVerdict {
    let base_h1 = (scar_thickness_mm / 5.0).min(1.0) * (cspg_concentration / 100.0).min(1.0);
    let h1 = match chondroitinase_applied {
        true => base_h1 * 0.3, // ChABC reduces but doesn't eliminate barrier
        false => base_h1,
    };
    NeuroObstructionVerdict {
        bounty_id: 193,
        name: "Glial Scar Irreversible Boundary".into(),
        region: NeuralRegion::SpinalCord,
        h1_obstruction: h1,
        reversible: false,       // glial scar is irreversible by definition
        critical_threshold: 0.0, // Any scar creates obstruction
    }
}

// ============================================================================
// Bounty 194: Huntingtin Protein Aggregation Limits
// ============================================================================

/// **Theorem (B194):**
/// Huntington's disease is caused by CAG repeat expansion in the
/// huntingtin gene (≥36 repeats). The polyglutamine (polyQ) tract
/// length determines aggregation propensity.
///
/// **Obstruction:** The nucleation rate $k_{nuc}$ scales exponentially
/// with polyQ length: $k_{nuc} \propto e^{c \cdot (Q - Q_{crit})}$
/// where $Q_{crit} \approx 36$ repeats.
/// H¹ > 0 when Q ≥ 36 (disease-causing range).
pub fn huntingtin_aggregation_limit(
    cag_repeat_count: usize,
    critical_repeat_count: usize, // Typically 36
) -> NeuroObstructionVerdict {
    let h1 = match cag_repeat_count >= critical_repeat_count {
        true => ((cag_repeat_count - critical_repeat_count) as f64 / 50.0).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 194,
        name: "Huntingtin Aggregation Limit".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: false, // Genetic: irreversible
        critical_threshold: critical_repeat_count as f64,
    }
}

// ============================================================================
// Bounty 195: TDP-43 Mislocalization in ALS
// ============================================================================

/// **Theorem (B195):**
/// TDP-43 (TAR DNA-binding protein 43) mislocalization from the nucleus
/// to the cytoplasm is the hallmark of ALS and frontotemporal dementia.
///
/// **Obstruction:** The nuclear/cytoplasmic ratio $R_{N/C}$ of TDP-43:
/// - Normal: $R_{N/C} > 1$ (predominantly nuclear)
/// - Pathological: $R_{N/C} < 1$ (cytoplasmic aggregation)
///
/// H¹ measures the degree of mislocalization.
pub fn tdp43_mislocalization(
    nuclear_concentration: f64,
    cytoplasmic_concentration: f64,
) -> NeuroObstructionVerdict {
    let ratio = match cytoplasmic_concentration > f64::EPSILON {
        true => nuclear_concentration / cytoplasmic_concentration,
        false => f64::INFINITY,
    };
    let h1 = match ratio < 1.0 {
        true => 1.0 - ratio,
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 195,
        name: "TDP-43 Mislocalization".into(),
        region: NeuralRegion::SpinalCord,
        h1_obstruction: h1,
        reversible: ratio > 0.5, // Partial rescue possible early
        critical_threshold: 1.0,
    }
}

// ============================================================================
// Bounty 196: Excitotoxicity — Glutamate Overflow
// ============================================================================

/// **Theorem (B196):**
/// Excitotoxicity occurs when extracellular glutamate [Glu]_e exceeds
/// the clearance capacity of astrocytic EAAT transporters, leading to
/// NMDA receptor overactivation, Ca²⁺ overload, and neuronal death.
///
/// **Obstruction:** The critical glutamate concentration [Glu]_crit:
///   $[Glu]_{crit} = \frac{V_{max}^{EAAT}}{K_m^{EAAT} + [Glu]_e}$
///
/// When [Glu]_e × time > clearance capacity, Ca²⁺ overload triggers
/// the mitochondrial permeability transition pore (mPTP), committing
/// the cell to death. H¹ measures the excitotoxic excess.
pub fn excitotoxicity_glutamate_limit(
    glutamate_concentration_um: f64,
    eaat_vmax: f64, // Maximum transport velocity
    eaat_km: f64,   // Michaelis-Menten constant
) -> NeuroObstructionVerdict {
    let clearance_rate = match eaat_km + glutamate_concentration_um > f64::EPSILON {
        true => eaat_vmax * glutamate_concentration_um / (eaat_km + glutamate_concentration_um),
        false => 0.0,
    };
    let excess = glutamate_concentration_um - clearance_rate;
    let h1 = match excess > 0.0 {
        true => (excess / glutamate_concentration_um.max(f64::EPSILON)).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 196,
        name: "Excitotoxicity Glutamate Overflow".into(),
        region: NeuralRegion::Hippocampus,
        h1_obstruction: h1,
        reversible: h1 < 0.5, // Early intervention possible
        critical_threshold: clearance_rate,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_alzheimers_below_threshold() {
        let v = alzheimers_amyloid_obstruction(0.05, 0.1, 2.0);
        assert!(
            v.h1_obstruction < 0.1,
            "Aβ42/40 ratio below critical: minimal obstruction"
        );
        assert!(v.reversible);
    }

    #[test]
    fn test_alzheimers_above_threshold() {
        let v = alzheimers_amyloid_obstruction(0.25, 0.1, 30.0);
        assert!(
            v.h1_obstruction > 0.5,
            "High Aβ ratio + 30% plaques: severe obstruction"
        );
    }

    #[test]
    fn test_parkinsons_early_stage() {
        let v = parkinsons_lewy_body_limits(20.0, 2);
        assert!(v.reversible, "Braak stage 2: potentially reversible");
    }

    #[test]
    fn test_parkinsons_late_stage() {
        let v = parkinsons_lewy_body_limits(80.0, 5);
        assert!(!v.reversible, "Braak stage 5: irreversible");
        assert!(v.h1_obstruction > 0.8);
    }

    #[test]
    fn test_ms_partial_demyelination() {
        let v = ms_myelin_coherence(&[0.1, 0.2, 0.0, 0.15]);
        assert!(v.h1_obstruction < 0.5, "Partial demyelination: recoverable");
        assert!(v.reversible);
    }

    #[test]
    fn test_ms_severe_demyelination() {
        let v = ms_myelin_coherence(&[0.8, 0.9, 0.7, 0.85]);
        assert!(v.h1_obstruction > 0.9, "Severe demyelination: signal lost");
    }

    #[test]
    fn test_prion_subcritical() {
        let v = prion_spread_bound(0.01, 10.0, 0.5);
        assert_eq!(v.h1_obstruction, 0.0, "R₀ < 1: prion cleared");
    }

    #[test]
    fn test_prion_supercritical() {
        let v = prion_spread_bound(0.1, 100.0, 0.5);
        assert!(v.h1_obstruction > 0.0, "R₀ > 1: exponential prion spread");
        assert!(!v.reversible, "Prion diseases are universally fatal");
    }

    #[test]
    fn test_synchronization_below_critical() {
        let v = neuron_synchronization_limit(0.5, 1.0);
        let k_c = 2.0 / std::f64::consts::PI;
        assert!(0.5 < k_c, "K=0.5 < K_c≈0.637: normal desynchronized state");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_synchronization_above_critical() {
        let v = neuron_synchronization_limit(2.0, 1.0);
        assert!(v.h1_obstruction > 0.0, "K=2 > K_c: pathological synchrony");
    }

    #[test]
    fn test_glial_scar_without_treatment() {
        let v = glial_scar_boundary(3.0, 80.0, false);
        assert!(!v.reversible, "Glial scar: irreversible");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_glial_scar_with_chondroitinase() {
        let without = glial_scar_boundary(3.0, 80.0, false);
        let with = glial_scar_boundary(3.0, 80.0, true);
        assert!(
            with.h1_obstruction < without.h1_obstruction,
            "ChABC reduces but doesn't eliminate the barrier"
        );
    }

    #[test]
    fn test_huntingtin_normal() {
        let v = huntingtin_aggregation_limit(25, 36);
        assert_eq!(v.h1_obstruction, 0.0, "25 CAG repeats: normal range");
    }

    #[test]
    fn test_huntingtin_pathological() {
        let v = huntingtin_aggregation_limit(45, 36);
        assert!(v.h1_obstruction > 0.0, "45 CAG repeats: Huntington's range");
    }

    #[test]
    fn test_tdp43_normal_localization() {
        let v = tdp43_mislocalization(80.0, 20.0);
        assert_eq!(
            v.h1_obstruction, 0.0,
            "N/C ratio = 4: normal nuclear TDP-43"
        );
    }

    #[test]
    fn test_tdp43_pathological() {
        let v = tdp43_mislocalization(20.0, 80.0);
        assert!(
            v.h1_obstruction > 0.0,
            "N/C ratio = 0.25: cytoplasmic aggregation"
        );
    }

    #[test]
    fn test_excitotoxicity_normal() {
        let v = excitotoxicity_glutamate_limit(5.0, 100.0, 10.0);
        assert_eq!(v.h1_obstruction, 0.0, "Normal glutamate: EAAT clears it");
    }

    #[test]
    fn test_excitotoxicity_overload() {
        let v = excitotoxicity_glutamate_limit(500.0, 100.0, 10.0);
        assert!(
            v.h1_obstruction > 0.0,
            "500 µM glutamate >> clearance: excitotoxic"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__neurodegeneration.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__neurodegeneration.rs bytes=13188 sha256=4279629fc2248856e7ee07e8a1eb9008c9de01582c1225011064fbfae06e709b


#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NeuralRegion {
    Cortex,
    Hippocampus,
    Substantia_Nigra,
    WhiteMatter,
    Brainstem,
    Cerebellum,
    SpinalCord,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FoldingState {
    Native,
    Misfolded,
    Aggregated,
}

#[derive(Debug, Clone)]
pub struct NeuroObstructionVerdict {
    pub bounty_id: usize,
    pub name: String,
    pub region: NeuralRegion,
    pub h1_obstruction: f64,
    pub reversible: bool,
    pub critical_threshold: f64,
}

pub fn alzheimers_amyloid_obstruction(
    abeta42_40_ratio: f64, // Aβ42/Aβ40 ratio (pathological > 0.1)
    critical_ratio: f64,
    plaque_load_percent: f64, // % of hippocampal volume covered
) -> NeuroObstructionVerdict {
    let nucleation_h1 = match abeta42_40_ratio > critical_ratio {
        true => ((abeta42_40_ratio - critical_ratio) / abeta42_40_ratio).min(1.0),
        false => 0.0,
    };
    let plaque_h1 = (plaque_load_percent / 100.0).min(1.0);
    let h1 = nucleation_h1.max(plaque_h1);

    NeuroObstructionVerdict {
        bounty_id: 186,
        name: "Amyloid Plaque Folding Error".into(),
        region: NeuralRegion::Hippocampus,
        h1_obstruction: h1,
        reversible: plaque_load_percent < 5.0,
        critical_threshold: critical_ratio,
    }
}

pub fn parkinsons_lewy_body_limits(
    dopaminergic_loss_percent: f64,
    braak_stage: usize, // 1-6, progression through brain regions
) -> NeuroObstructionVerdict {
    let stage_weight = (braak_stage as f64 / 6.0).min(1.0);
    let neuronal_h1 = (dopaminergic_loss_percent / 100.0).min(1.0);
    let h1 = neuronal_h1.max(stage_weight);

    NeuroObstructionVerdict {
        bounty_id: 187,
        name: "Lewy Body Accumulation Limit".into(),
        region: NeuralRegion::Substantia_Nigra,
        h1_obstruction: h1,
        reversible: braak_stage <= 2,
        critical_threshold: 60.0, // Motor symptom threshold
    }
}

pub fn ms_myelin_coherence(
    demyelination_fractions: &[f64], // Fraction demyelinated at each node
) -> NeuroObstructionVerdict {
    let total_integrity: f64 = demyelination_fractions
        .iter()
        .map(|&d| 1.0 - d.clamp(0.0, 1.0))
        .fold(1.0_f64, |acc, i| acc * i);

    let h1 = 1.0 - total_integrity;

    NeuroObstructionVerdict {
        bounty_id: 188,
        name: "Myelin Sheath Coherence".into(),
        region: NeuralRegion::WhiteMatter,
        h1_obstruction: h1,
        reversible: h1 < 0.3, // Remyelination possible below 30% damage
        critical_threshold: 0.5,
    }
}

pub fn prion_spread_bound(
    conversion_rate: f64,
    prpc_concentration: f64,
    clearance_rate: f64,
) -> NeuroObstructionVerdict {
    let r0 = match clearance_rate > f64::EPSILON {
        true => conversion_rate * prpc_concentration / clearance_rate,
        false => f64::INFINITY,
    };
    let h1 = match r0 > 1.0 {
        true => (r0 - 1.0).min(10.0) / 10.0,
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 189,
        name: "Prion Spread Cohomological Bound".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: false,       // Prion diseases are universally fatal
        critical_threshold: 1.0, // R₀ = 1 is the critical boundary
    }
}

pub fn neuron_synchronization_limit(
    coupling_strength: f64,
    frequency_distribution_at_zero: f64,
) -> NeuroObstructionVerdict {
    let k_critical = match frequency_distribution_at_zero > f64::EPSILON {
        true => 2.0 / (std::f64::consts::PI * frequency_distribution_at_zero),
        false => f64::INFINITY,
    };
    let h1 = match coupling_strength > k_critical {
        true => ((coupling_strength - k_critical) / coupling_strength).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 190,
        name: "Neuron Firing Synchronization Limit".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: true, // Anti-epileptic drugs can reduce coupling
        critical_threshold: k_critical,
    }
}

pub fn neuroinflammation_cytokine_limit(
    pro_inflammatory_gain: f64,  // TNF-α + IL-1β + IL-6 + IFN-γ
    anti_inflammatory_gain: f64, // IL-10 + TGF-β
) -> NeuroObstructionVerdict {
    let net_gain = pro_inflammatory_gain - anti_inflammatory_gain;
    let h1 = match net_gain > 0.0 {
        true => (net_gain / pro_inflammatory_gain.max(f64::EPSILON)).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 191,
        name: "Neuroinflammation Cytokine Limit".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: true, // Anti-inflammatory therapy exists
        critical_threshold: anti_inflammatory_gain,
    }
}

pub fn neural_stem_cell_boundary(
    niche_factor_strength: f64, // 0-1, normalized
    inhibitory_factor_strength: f64,
    age_decline_factor: f64, // 0-1, 1 = young, 0 = old
) -> NeuroObstructionVerdict {
    let regenerative_potential = niche_factor_strength * age_decline_factor;
    let h1 = match inhibitory_factor_strength > regenerative_potential {
        true => ((inhibitory_factor_strength - regenerative_potential)
            / inhibitory_factor_strength.max(f64::EPSILON))
        .min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 192,
        name: "Neural Stem Cell Regeneration Boundary".into(),
        region: NeuralRegion::Hippocampus,
        h1_obstruction: h1,
        reversible: age_decline_factor > 0.5,
        critical_threshold: inhibitory_factor_strength,
    }
}

pub fn glial_scar_boundary(
    scar_thickness_mm: f64,
    cspg_concentration: f64, // Chondroitin sulfate proteoglycan level
    chondroitinase_applied: bool,
) -> NeuroObstructionVerdict {
    let base_h1 = (scar_thickness_mm / 5.0).min(1.0) * (cspg_concentration / 100.0).min(1.0);
    let h1 = match chondroitinase_applied {
        true => base_h1 * 0.3, // ChABC reduces but doesn't eliminate barrier
        false => base_h1,
    };
    NeuroObstructionVerdict {
        bounty_id: 193,
        name: "Glial Scar Irreversible Boundary".into(),
        region: NeuralRegion::SpinalCord,
        h1_obstruction: h1,
        reversible: false,       // glial scar is irreversible by definition
        critical_threshold: 0.0, // Any scar creates obstruction
    }
}

pub fn huntingtin_aggregation_limit(
    cag_repeat_count: usize,
    critical_repeat_count: usize, // Typically 36
) -> NeuroObstructionVerdict {
    let h1 = match cag_repeat_count >= critical_repeat_count {
        true => ((cag_repeat_count - critical_repeat_count) as f64 / 50.0).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 194,
        name: "Huntingtin Aggregation Limit".into(),
        region: NeuralRegion::Cortex,
        h1_obstruction: h1,
        reversible: false, // Genetic: irreversible
        critical_threshold: critical_repeat_count as f64,
    }
}

pub fn tdp43_mislocalization(
    nuclear_concentration: f64,
    cytoplasmic_concentration: f64,
) -> NeuroObstructionVerdict {
    let ratio = match cytoplasmic_concentration > f64::EPSILON {
        true => nuclear_concentration / cytoplasmic_concentration,
        false => f64::INFINITY,
    };
    let h1 = match ratio < 1.0 {
        true => 1.0 - ratio,
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 195,
        name: "TDP-43 Mislocalization".into(),
        region: NeuralRegion::SpinalCord,
        h1_obstruction: h1,
        reversible: ratio > 0.5, // Partial rescue possible early
        critical_threshold: 1.0,
    }
}

pub fn excitotoxicity_glutamate_limit(
    glutamate_concentration_um: f64,
    eaat_vmax: f64, // Maximum transport velocity
    eaat_km: f64,   // Michaelis-Menten constant
) -> NeuroObstructionVerdict {
    let clearance_rate = match eaat_km + glutamate_concentration_um > f64::EPSILON {
        true => eaat_vmax * glutamate_concentration_um / (eaat_km + glutamate_concentration_um),
        false => 0.0,
    };
    let excess = glutamate_concentration_um - clearance_rate;
    let h1 = match excess > 0.0 {
        true => (excess / glutamate_concentration_um.max(f64::EPSILON)).min(1.0),
        false => 0.0,
    };
    NeuroObstructionVerdict {
        bounty_id: 196,
        name: "Excitotoxicity Glutamate Overflow".into(),
        region: NeuralRegion::Hippocampus,
        h1_obstruction: h1,
        reversible: h1 < 0.5, // Early intervention possible
        critical_threshold: clearance_rate,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_alzheimers_below_threshold() {
        let v = alzheimers_amyloid_obstruction(0.05, 0.1, 2.0);
        assert!(
            v.h1_obstruction < 0.1,
            "Aβ42/40 ratio below critical: minimal obstruction"
        );
        assert!(v.reversible);
    }

    #[test]
    fn test_alzheimers_above_threshold() {
        let v = alzheimers_amyloid_obstruction(0.25, 0.1, 30.0);
        assert!(
            v.h1_obstruction > 0.5,
            "High Aβ ratio + 30% plaques: severe obstruction"
        );
    }

    #[test]
    fn test_parkinsons_early_stage() {
        let v = parkinsons_lewy_body_limits(20.0, 2);
        assert!(v.reversible, "Braak stage 2: potentially reversible");
    }

    #[test]
    fn test_parkinsons_late_stage() {
        let v = parkinsons_lewy_body_limits(80.0, 5);
        assert!(!v.reversible, "Braak stage 5: irreversible");
        assert!(v.h1_obstruction > 0.8);
    }

    #[test]
    fn test_ms_partial_demyelination() {
        let v = ms_myelin_coherence(&[0.1, 0.2, 0.0, 0.15]);
        assert!(v.h1_obstruction < 0.5, "Partial demyelination: recoverable");
        assert!(v.reversible);
    }

    #[test]
    fn test_ms_severe_demyelination() {
        let v = ms_myelin_coherence(&[0.8, 0.9, 0.7, 0.85]);
        assert!(v.h1_obstruction > 0.9, "Severe demyelination: signal lost");
    }

    #[test]
    fn test_prion_subcritical() {
        let v = prion_spread_bound(0.01, 10.0, 0.5);
        assert_eq!(v.h1_obstruction, 0.0, "R₀ < 1: prion cleared");
    }

    #[test]
    fn test_prion_supercritical() {
        let v = prion_spread_bound(0.1, 100.0, 0.5);
        assert!(v.h1_obstruction > 0.0, "R₀ > 1: exponential prion spread");
        assert!(!v.reversible, "Prion diseases are universally fatal");
    }

    #[test]
    fn test_synchronization_below_critical() {
        let v = neuron_synchronization_limit(0.5, 1.0);
        let k_c = 2.0 / std::f64::consts::PI;
        assert!(0.5 < k_c, "K=0.5 < K_c≈0.637: normal desynchronized state");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_synchronization_above_critical() {
        let v = neuron_synchronization_limit(2.0, 1.0);
        assert!(v.h1_obstruction > 0.0, "K=2 > K_c: pathological synchrony");
    }

    #[test]
    fn test_glial_scar_without_treatment() {
        let v = glial_scar_boundary(3.0, 80.0, false);
        assert!(!v.reversible, "Glial scar: irreversible");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_glial_scar_with_chondroitinase() {
        let without = glial_scar_boundary(3.0, 80.0, false);
        let with = glial_scar_boundary(3.0, 80.0, true);
        assert!(
            with.h1_obstruction < without.h1_obstruction,
            "ChABC reduces but doesn't eliminate the barrier"
        );
    }

    #[test]
    fn test_huntingtin_normal() {
        let v = huntingtin_aggregation_limit(25, 36);
        assert_eq!(v.h1_obstruction, 0.0, "25 CAG repeats: normal range");
    }

    #[test]
    fn test_huntingtin_pathological() {
        let v = huntingtin_aggregation_limit(45, 36);
        assert!(v.h1_obstruction > 0.0, "45 CAG repeats: Huntington's range");
    }

    #[test]
    fn test_tdp43_normal_localization() {
        let v = tdp43_mislocalization(80.0, 20.0);
        assert_eq!(
            v.h1_obstruction, 0.0,
            "N/C ratio = 4: normal nuclear TDP-43"
        );
    }

    #[test]
    fn test_tdp43_pathological() {
        let v = tdp43_mislocalization(20.0, 80.0);
        assert!(
            v.h1_obstruction > 0.0,
            "N/C ratio = 0.25: cytoplasmic aggregation"
        );
    }

    #[test]
    fn test_excitotoxicity_normal() {
        let v = excitotoxicity_glutamate_limit(5.0, 100.0, 10.0);
        assert_eq!(v.h1_obstruction, 0.0, "Normal glutamate: EAAT clears it");
    }

    #[test]
    fn test_excitotoxicity_overload() {
        let v = excitotoxicity_glutamate_limit(500.0, 100.0, 10.0);
        assert!(
            v.h1_obstruction > 0.0,
            "500 µM glutamate >> clearance: excitotoxic"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__neurodegeneration.rs
