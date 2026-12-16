// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__tumor_microenvironment.rs bytes=26822 sha256=b83b241097029de7c12c33eb443306baa67e0fb6d5e70196116ece3e8fb4de6d
//! --- yaml
//! title: tumor_microenvironment_topology
//! file_name: tumor_microenvironment.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l176/tumor_microenvironment.rs
//! lambda: L176
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Topological Oncology
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounties 172–185: Oncology & Tumor Microenvironment (TME) Topology
//!
//! This module formalizes 14 bounties from the Oncology/TME subsystem
//! as topological obstruction problems. Each biological mechanism is
//! modeled as a presheaf on the tumor site with an H¹ obstruction
//! encoding the pathological boundary that prevents therapeutic efficacy.
//!
//! ## Unified Framework
//!
//! The Tumor Microenvironment is a topological space $\mathcal{T}$
//! stratified into zones:
//! - **Core:** Hypoxic, necrotic center (β₀ disconnected)
//! - **Rim:** Proliferative invasion front (H¹ expansion boundary)
//! - **Stroma:** Extracellular matrix + immune infiltrate
//! - **Vasculature:** Angiogenic network (β₁ loops)
//!
//! Each bounty defines a presheaf over $\mathcal{T}$ whose H¹ obstruction
//! encodes a specific therapeutic limit.

// ============================================================================
// Core Types: The TME Site
// ============================================================================

/// A zone in the tumor microenvironment.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TmeZone {
    Core,
    Rim,
    Stroma,
    Vasculature,
}

/// A concentration value (dimensionless, normalized to [0, 1]).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Concentration(pub f64);

impl Concentration {
    pub fn clamp(val: f64) -> Self {
        Concentration(val.max(0.0).min(1.0))
    }
}

/// A topological measurement of a biological parameter.
#[derive(Debug, Clone)]
pub struct BiologicalSection {
    pub zone: TmeZone,
    pub parameter: String,
    pub value: Concentration,
}

/// The obstruction verdict for a TME process.
#[derive(Debug, Clone)]
pub struct TmeObstructionVerdict {
    pub bounty_id: usize,
    pub name: String,
    pub h1_obstruction: f64,
    pub therapeutic_window: Option<(f64, f64)>,
    pub is_tractable: bool,
}

// ============================================================================
// Bounty 172: Extracellular Vesicle (EV) Communication Limits
// ============================================================================

/// **Theorem (B172):**
/// Extracellular vesicles (exosomes, microvesicles) mediate intercellular
/// communication in the TME. The H¹ obstruction measures the communication
/// range limit: EVs can only propagate signals within a characteristic
/// diffusion radius $r_{EV}$. Beyond this radius, the signal presheaf
/// has no global section (the message degrades below detection threshold).
///
/// **Obstruction:** Signal attenuation follows $S(r) = S_0 \cdot e^{-r/\lambda}$
/// where $\lambda$ is the mean free path. H¹ > 0 when $r > 3\lambda$.
pub fn ev_communication_limit(
    signal_strength: f64,
    mean_free_path: f64,
    distance: f64,
) -> TmeObstructionVerdict {
    let attenuation = signal_strength * (-distance / mean_free_path).exp();
    let threshold = 0.05; // 5% of original signal = detection limit
    let h1 = match attenuation < threshold {
        true => 1.0 - attenuation / threshold,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 172,
        name: "EV Communication Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < f64::EPSILON {
            true => Some((0.0, distance)),
            false => Some((0.0, 3.0 * mean_free_path)),
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

// ============================================================================
// Bounty 173: Matrix Metalloproteinase (MMP) Bounds in GBM Invasion
// ============================================================================

/// **Theorem (B173):**
/// MMPs degrade the extracellular matrix (ECM) enabling GBM invasion.
/// The invasion front velocity $v_{inv}$ is bounded by the balance
/// between MMP activity and ECM synthesis:
///
///   $v_{inv} = k_{MMP} \cdot [MMP] - k_{ECM} \cdot [ECM_{synth}]$
///
/// **Obstruction:** When $k_{ECM} \cdot [ECM] > k_{MMP} \cdot [MMP]$,
/// the invasion front stalls. H¹ measures the margin by which
/// ECM repair outpaces MMP degradation. H¹ = 0 means invasion is halted.
pub fn mmp_invasion_bound(
    mmp_activity: f64,  // k_MMP * [MMP]
    ecm_synthesis: f64, // k_ECM * [ECM_synth]
) -> TmeObstructionVerdict {
    let invasion_velocity = mmp_activity - ecm_synthesis;
    let h1 = match invasion_velocity > 0.0 {
        true => invasion_velocity / mmp_activity.max(f64::EPSILON),
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 173,
        name: "MMP Invasion Bound".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 > 0.0 {
            true => None,
            false => Some((ecm_synthesis, mmp_activity)),
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

// ============================================================================
// Bounty 174: Astrocyte Reactivity vs Topos Boundaries
// ============================================================================

/// **Theorem (B174):**
/// Reactive astrocytosis creates a physical and biochemical barrier
/// (the "astrocytic cage") around the tumor. The reactivity level R
/// is modeled on a spectrum:
///
/// - R < R_crit: astrocytes are permissive (H¹ = 0, tumor expands)
/// - R > R_crit: astrocytes form an impenetrable boundary (H¹ > 0)
///
/// **Obstruction:** The critical reactivity R_crit is the topological
/// boundary where the astrocytic presheaf transitions from "open"
/// (permissive sections) to "closed" (barrier sections).
pub fn astrocyte_reactivity_boundary(
    reactivity: f64,
    critical_threshold: f64,
) -> TmeObstructionVerdict {
    let h1 = match reactivity > critical_threshold {
        true => (reactivity - critical_threshold) / reactivity.max(f64::EPSILON),
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 174,
        name: "Astrocyte Reactivity Boundary".into(),
        h1_obstruction: h1,
        therapeutic_window: Some((0.0, critical_threshold)),
        is_tractable: reactivity <= critical_threshold,
    }
}

// ============================================================================
// Bounty 175: Radiation Necrosis vs Tumor Eradication Threshold
// ============================================================================

/// **Theorem (B175):**
/// Radiation therapy kills tumor cells but also induces necrosis in
/// healthy tissue. The therapeutic ratio $\tau$ is:
///
///   $\tau = \frac{\text{Tumor Cell Kill}}{\text{Healthy Tissue Necrosis}}$
///
/// **Obstruction:** There exists a maximum dose $D_{max}$ beyond which
/// $\tau < 1$ (more damage than benefit). The H¹ obstruction measures
/// the distance from the optimal dose $D_{opt}$ that maximizes $\tau$.
///
/// The Linear-Quadratic (LQ) model: $S = e^{-\alpha D - \beta D^2}$
pub fn radiation_threshold(
    dose_gy: f64,
    alpha_tumor: f64, // Tumor radiosensitivity
    beta_tumor: f64,
    alpha_healthy: f64, // Healthy tissue radiosensitivity
    beta_healthy: f64,
) -> TmeObstructionVerdict {
    let tumor_kill = 1.0 - (-alpha_tumor * dose_gy - beta_tumor * dose_gy * dose_gy).exp();
    let healthy_damage = 1.0 - (-alpha_healthy * dose_gy - beta_healthy * dose_gy * dose_gy).exp();
    let therapeutic_ratio = match healthy_damage > f64::EPSILON {
        true => tumor_kill / healthy_damage,
        false => f64::INFINITY,
    };
    let h1 = match therapeutic_ratio < 1.0 {
        true => 1.0 - therapeutic_ratio,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 175,
        name: "Radiation Necrosis Threshold".into(),
        h1_obstruction: h1,
        therapeutic_window: match therapeutic_ratio >= 1.0 {
            true => Some((0.0, dose_gy)),
            false => None,
        },
        is_tractable: therapeutic_ratio >= 1.0,
    }
}

// ============================================================================
// Bounty 176: TAM Polarization Limits
// ============================================================================

/// **Theorem (B176):**
/// Tumor-Associated Macrophages exist on a polarization spectrum:
/// - M1: pro-inflammatory, anti-tumor
/// - M2: anti-inflammatory, pro-tumor
///
/// The TME drives M1→M2 repolarization via cytokine gradients (IL-4, IL-10).
/// **Obstruction:** The M1/M2 ratio $\rho = [M1]/[M2]$ has a critical
/// threshold $\rho_{crit}$ below which the immune response is suppressed.
/// H¹ measures the degree of immunosuppressive polarization.
pub fn tam_polarization_limit(
    m1_fraction: f64,
    m2_fraction: f64,
    critical_ratio: f64,
) -> TmeObstructionVerdict {
    let ratio = match m2_fraction > f64::EPSILON {
        true => m1_fraction / m2_fraction,
        false => f64::INFINITY,
    };
    let h1 = match ratio < critical_ratio {
        true => (critical_ratio - ratio) / critical_ratio,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 176,
        name: "TAM Polarization Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: match ratio >= critical_ratio {
            true => Some((m1_fraction, m2_fraction)),
            false => None,
        },
        is_tractable: ratio >= critical_ratio,
    }
}

// ============================================================================
// Bounty 177: Ion Channel Dysregulation in Tumor Motility
// ============================================================================

/// **Theorem (B177):**
/// Tumor cell motility depends on ion channel activity (K⁺, Cl⁻, Ca²⁺).
/// Dysregulated channels alter cell volume and membrane potential,
/// enabling migration through narrow ECM pores.
///
/// **Obstruction:** The motility index $M = f(\Delta V_m, \Delta V_{cell})$
/// where $\Delta V_m$ is membrane potential deviation from resting and
/// $\Delta V_{cell}$ is cell volume change. H¹ measures how far the
/// channel state is from the "immotile" equilibrium.
pub fn ion_channel_motility(
    membrane_potential_mv: f64, // Current membrane potential
    resting_potential_mv: f64,  // Normal resting potential (~-70 mV)
    volume_change_pct: f64,     // Cell volume change (%)
) -> TmeObstructionVerdict {
    let depolarization = (membrane_potential_mv - resting_potential_mv).abs();
    let motility_index = (depolarization / 30.0 + volume_change_pct / 20.0).min(1.0);
    let h1 = motility_index;
    TmeObstructionVerdict {
        bounty_id: 177,
        name: "Ion Channel Motility Dysregulation".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < 0.3 {
            true => Some((resting_potential_mv - 10.0, resting_potential_mv + 10.0)),
            false => None,
        },
        is_tractable: h1 < 0.3,
    }
}

// ============================================================================
// Bounty 178: HIF-1α Limit Modeling
// ============================================================================

/// **Theorem (B178):**
/// Hypoxia-Inducible Factor 1-alpha (HIF-1α) is stabilized under low
/// O₂ conditions (< 2% pO₂), driving angiogenesis, glycolysis, and
/// invasion gene expression.
///
/// **Obstruction:** Under normoxia, HIF-1α is continuously degraded
/// via PHD/VHL pathway (H¹ = 0, controlled). Under hypoxia, HIF-1α
/// accumulates exponentially: H¹ > 0 proportional to the hypoxic
/// area fraction of the tumor.
pub fn hif1a_hypoxia_limit(
    po2_percent: f64,       // Tissue oxygen percentage
    hypoxia_threshold: f64, // Typically ~2%
) -> TmeObstructionVerdict {
    let h1 = match po2_percent < hypoxia_threshold {
        true => (hypoxia_threshold - po2_percent) / hypoxia_threshold,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 178,
        name: "HIF-1α Hypoxia Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: Some((hypoxia_threshold, 21.0)), // normoxia range
        is_tractable: po2_percent >= hypoxia_threshold,
    }
}

// ============================================================================
// Bounty 179: Telomerase Stabilization Limits
// ============================================================================

/// **Theorem (B179):**
/// Telomerase (hTERT) is reactivated in ~90% of GBM, conferring
/// replicative immortality. The Hayflick limit is bypassed.
///
/// **Obstruction:** The normal cell has a telomere erosion function
/// $L(n) = L_0 - \delta \cdot n$ (length after n divisions). At
/// $L(n) = L_{crit}$, replicative senescence is triggered.
/// Telomerase maintains $L(n) \geq L_{crit}$ indefinitely: H¹ > 0
/// measures the immortalization margin.
pub fn telomerase_stabilization(
    telomere_length_kb: f64, // Current telomere length (kb)
    critical_length_kb: f64, // Senescence threshold (~4-6 kb)
    telomerase_active: bool,
) -> TmeObstructionVerdict {
    let margin = telomere_length_kb - critical_length_kb;
    let h1 = match telomerase_active {
        true => match margin > 0.0 {
            true => margin / telomere_length_kb, // Immortalization active
            false => 0.0,
        },
        false => 0.0, // No telomerase = normal erosion
    };
    TmeObstructionVerdict {
        bounty_id: 179,
        name: "Telomerase Stabilization Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: match telomerase_active {
            true => None, // No window while telomerase is active
            false => Some((critical_length_kb, telomere_length_kb)),
        },
        is_tractable: !telomerase_active,
    }
}

// ============================================================================
// Bounty 180: Immune Checkpoint Inhibitor Efficacy Boundaries
// ============================================================================

/// **Theorem (B180):**
/// Immune checkpoint inhibitors (anti-PD-1, anti-CTLA-4) fail in GBM
/// due to the immunosuppressive TME. The H¹ obstruction measures the
/// cumulative immunosuppressive barrier.
///
/// **Obstruction factors:**
/// 1. Low Tumor Mutational Burden (TMB) → few neoantigens
/// 2. M2-polarized TAMs (Bounty 176)
/// 3. Regulatory T-cells (Tregs) in the stroma
/// 4. Blood-Brain Barrier (BBB) limiting drug penetration
pub fn checkpoint_inhibitor_efficacy(
    tmb_mutations_per_mb: f64, // Tumor Mutational Burden
    m1_m2_ratio: f64,          // From B176
    treg_fraction: f64,        // Fraction of Tregs among TILs
    bbb_penetration: f64,      // Drug crossing BBB (0-1)
) -> TmeObstructionVerdict {
    let tmb_factor = match tmb_mutations_per_mb > 10.0 {
        true => 0.0,
        false => (10.0 - tmb_mutations_per_mb) / 10.0,
    };
    let tam_factor = match m1_m2_ratio > 1.0 {
        true => 0.0,
        false => 1.0 - m1_m2_ratio,
    };
    let treg_factor = treg_fraction.min(1.0);
    let bbb_factor = 1.0 - bbb_penetration.clamp(0.0, 1.0);

    let h1 = (tmb_factor + tam_factor + treg_factor + bbb_factor) / 4.0;

    TmeObstructionVerdict {
        bounty_id: 180,
        name: "Checkpoint Inhibitor Efficacy Boundary".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < 0.25 {
            true => Some((0.0, 1.0)),
            false => None,
        },
        is_tractable: h1 < 0.25,
    }
}

// ============================================================================
// Bounty 181: Viral Vector Therapy Bounds
// ============================================================================

/// **Theorem (B181):**
/// Oncolytic virus therapy (OV) requires viral replication to
/// outpace both immune clearance and tumor growth. The replication
/// number $R_0^{virus}$ must exceed 1 for therapeutic effect.
///
/// **Obstruction:** $R_0 = \frac{\beta \cdot N}{\gamma + \delta}$
/// where β=infection rate, N=tumor cells, γ=immune clearance, δ=viral decay.
/// H¹ > 0 when $R_0 < 1$ (virus is cleared before therapeutic effect).
pub fn viral_vector_therapy_bound(
    infection_rate: f64,
    tumor_cell_count: f64,
    immune_clearance: f64,
    viral_decay: f64,
) -> TmeObstructionVerdict {
    let r0 = match immune_clearance + viral_decay > f64::EPSILON {
        true => infection_rate * tumor_cell_count / (immune_clearance + viral_decay),
        false => f64::INFINITY,
    };
    let h1 = match r0 < 1.0 {
        true => 1.0 - r0,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 181,
        name: "Viral Vector Therapy Bound".into(),
        h1_obstruction: h1,
        therapeutic_window: match r0 >= 1.0 {
            true => Some((1.0, r0)),
            false => None,
        },
        is_tractable: r0 >= 1.0,
    }
}

// ============================================================================
// Bounty 182: Exosome Signaling Obstruction
// ============================================================================

/// **Theorem (B182):**
/// Tumor-derived exosomes reprogram the pre-metastatic niche.
/// The signaling range is bounded by exosome half-life $t_{1/2}$
/// and circulatory clearance rate $k_{clear}$.
///
/// **Obstruction:** Exosome signal intensity at distance d:
/// $I(d) = I_0 \cdot e^{-k_{clear} \cdot d/v_{circ}}$
/// H¹ > 0 beyond the effective signaling radius.
pub fn exosome_signaling_obstruction(
    initial_intensity: f64,
    clearance_rate: f64,
    circulation_velocity: f64,
    target_distance: f64,
) -> TmeObstructionVerdict {
    let effective_distance = match circulation_velocity > f64::EPSILON {
        true => clearance_rate * target_distance / circulation_velocity,
        false => f64::INFINITY,
    };
    let signal = initial_intensity * (-effective_distance).exp();
    let threshold = 0.01;
    let h1 = match signal < threshold {
        true => 1.0,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 182,
        name: "Exosome Signaling Obstruction".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < f64::EPSILON {
            true => Some((0.0, target_distance)),
            false => None,
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

// ============================================================================
// Bounty 183: Mechanical Solid-Stress Boundaries
// ============================================================================

/// **Theorem (B183):**
/// Solid stress (compressive forces from tumor growth against brain
/// parenchyma) collapses blood vessels in the tumor core, creating
/// hypoxia and drug delivery failure.
///
/// **Obstruction:** Solid stress $\sigma_s$ exceeds the vessel collapse
/// threshold $\sigma_{crit}$ (typically ~6-10 mmHg in brain tissue).
/// H¹ measures the fraction of vessels collapsed.
pub fn solid_stress_boundary(
    solid_stress_mmhg: f64,
    vessel_collapse_threshold: f64,
) -> TmeObstructionVerdict {
    let h1 = match solid_stress_mmhg > vessel_collapse_threshold {
        true => ((solid_stress_mmhg - vessel_collapse_threshold)
            / solid_stress_mmhg.max(f64::EPSILON))
        .min(1.0),
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 183,
        name: "Solid Stress Vessel Collapse".into(),
        h1_obstruction: h1,
        therapeutic_window: Some((0.0, vessel_collapse_threshold)),
        is_tractable: solid_stress_mmhg <= vessel_collapse_threshold,
    }
}

// ============================================================================
// Bounty 184: Autophagy Regulation Limits in TME
// ============================================================================

/// **Theorem (B184):**
/// Autophagy is a double-edged sword in GBM:
/// - Pro-survival: tumor cells recycle nutrients under stress (promotes resistance)
/// - Pro-death: excessive autophagy triggers autophagic cell death
///
/// **Obstruction:** The autophagy flux $\phi_{auto}$ has a biphasic
/// relationship with cell survival:
/// - $\phi < \phi_{low}$: insufficient recycling → apoptosis
/// - $\phi_{low} < \phi < \phi_{high}$: survival zone
/// - $\phi > \phi_{high}$: autophagic death
///
/// H¹ measures the distance from the therapeutic kill zones.
pub fn autophagy_regulation_limit(
    autophagy_flux: f64,
    survival_low: f64,
    survival_high: f64,
) -> TmeObstructionVerdict {
    let h1 = match (
        autophagy_flux < survival_low,
        autophagy_flux > survival_high,
    ) {
        (true, _) => 0.0, // Below survival → apoptosis (therapeutic!)
        (_, true) => 0.0, // Above survival → autophagic death (therapeutic!)
        (false, false) => {
            // In survival zone: tumor survives, H¹ > 0
            let mid = (survival_low + survival_high) / 2.0;
            let range = survival_high - survival_low;
            1.0 - (2.0 * (autophagy_flux - mid).abs() / range)
        }
    };
    TmeObstructionVerdict {
        bounty_id: 184,
        name: "Autophagy Regulation Limit".into(),
        h1_obstruction: h1.max(0.0),
        therapeutic_window: Some((survival_high, f64::INFINITY)),
        is_tractable: autophagy_flux < survival_low || autophagy_flux > survival_high,
    }
}

// ============================================================================
// Bounty 185: GBM-to-Astrocyte Reprogramming Bounds
// ============================================================================

/// **Theorem (B185):**
/// Transdifferentiation of GBM cells into benign astrocytes requires
/// overcoming an epigenetic energy barrier $\Delta E_{epi}$.
/// The Waddington landscape models cell fate as a potential surface.
///
/// **Obstruction:** The reprogramming energy must exceed the barrier:
/// $E_{reprogram} > \Delta E_{epi}$. The barrier height is determined by
/// the number of epigenetic locks (DNA methylation, histone modifications)
/// that must be simultaneously reprogrammed.
///
/// H¹ measures the fraction of the barrier not yet overcome.
pub fn gbm_reprogramming_bound(
    reprogramming_energy: f64,
    epigenetic_barrier: f64,
    lock_count: usize,
) -> TmeObstructionVerdict {
    let per_lock_cost = epigenetic_barrier / lock_count.max(1) as f64;
    let locks_overcome = (reprogramming_energy / per_lock_cost).floor() as usize;
    let h1 = match locks_overcome >= lock_count {
        true => 0.0,
        false => (lock_count - locks_overcome) as f64 / lock_count as f64,
    };
    TmeObstructionVerdict {
        bounty_id: 185,
        name: "GBM-to-Astrocyte Reprogramming Bound".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < f64::EPSILON {
            true => Some((epigenetic_barrier, reprogramming_energy)),
            false => None,
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ev_within_range() {
        let v = ev_communication_limit(1.0, 10.0, 5.0);
        assert!(v.is_tractable, "Within 3λ: signal is above threshold");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_ev_beyond_range() {
        let v = ev_communication_limit(1.0, 1.0, 50.0);
        assert!(!v.is_tractable, "50x mean free path: signal lost");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_mmp_invasion_halted() {
        let v = mmp_invasion_bound(0.3, 0.5);
        assert!(v.is_tractable, "ECM synthesis > MMP: invasion halted");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_mmp_invasion_active() {
        let v = mmp_invasion_bound(0.8, 0.2);
        assert!(!v.is_tractable, "MMP > ECM: invasion active");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_radiation_therapeutic_window() {
        let v = radiation_threshold(2.0, 0.3, 0.03, 0.1, 0.01);
        assert!(
            v.therapeutic_ratio_viable(),
            "Tumor α > Healthy α: therapeutic ratio > 1"
        );
    }

    #[test]
    fn test_tam_immunosuppressed() {
        let v = tam_polarization_limit(0.2, 0.8, 0.5);
        assert!(!v.is_tractable, "M1/M2 < critical: immunosuppressed");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_hif1a_normoxia() {
        let v = hif1a_hypoxia_limit(10.0, 2.0);
        assert!(v.is_tractable, "10% O₂ > 2% threshold: normoxia");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_hif1a_hypoxia() {
        let v = hif1a_hypoxia_limit(0.5, 2.0);
        assert!(!v.is_tractable, "0.5% O₂ < 2%: severe hypoxia");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_telomerase_immortalized() {
        let v = telomerase_stabilization(8.0, 5.0, true);
        assert!(
            !v.is_tractable,
            "Telomerase active: immortalization barrier"
        );
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_viral_vector_subcritical() {
        let v = viral_vector_therapy_bound(0.001, 1000.0, 5.0, 2.0);
        assert!(
            !v.is_tractable,
            "R₀ < 1: virus cleared before therapeutic effect"
        );
    }

    #[test]
    fn test_solid_stress_vessel_collapse() {
        let v = solid_stress_boundary(15.0, 8.0);
        assert!(!v.is_tractable, "15 mmHg > 8 mmHg: vessels collapsed");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_gbm_reprogramming_partial() {
        let v = gbm_reprogramming_bound(5.0, 20.0, 10);
        assert!(!v.is_tractable, "Only overcame 2/10 epigenetic locks");
        assert!(v.h1_obstruction > 0.0);
    }
}

// Helper for tests
impl TmeObstructionVerdict {
    fn therapeutic_ratio_viable(&self) -> bool {
        self.is_tractable
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__tumor_microenvironment.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__tumor_microenvironment.rs bytes=14984 sha256=3621ac393a57e3c5f544b2b8a3f744e71554b5eacbd20cf9697fbeca7e4f39d7


#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TmeZone {
    Core,
    Rim,
    Stroma,
    Vasculature,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Concentration(pub f64);

impl Concentration {
    pub fn clamp(val: f64) -> Self {
        Concentration(val.max(0.0).min(1.0))
    }
}

#[derive(Debug, Clone)]
pub struct BiologicalSection {
    pub zone: TmeZone,
    pub parameter: String,
    pub value: Concentration,
}

#[derive(Debug, Clone)]
pub struct TmeObstructionVerdict {
    pub bounty_id: usize,
    pub name: String,
    pub h1_obstruction: f64,
    pub therapeutic_window: Option<(f64, f64)>,
    pub is_tractable: bool,
}

pub fn ev_communication_limit(
    signal_strength: f64,
    mean_free_path: f64,
    distance: f64,
) -> TmeObstructionVerdict {
    let attenuation = signal_strength * (-distance / mean_free_path).exp();
    let threshold = 0.05; // 5% of original signal = detection limit
    let h1 = match attenuation < threshold {
        true => 1.0 - attenuation / threshold,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 172,
        name: "EV Communication Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < f64::EPSILON {
            true => Some((0.0, distance)),
            false => Some((0.0, 3.0 * mean_free_path)),
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

pub fn mmp_invasion_bound(
    mmp_activity: f64,  // k_MMP * [MMP]
    ecm_synthesis: f64, // k_ECM * [ECM_synth]
) -> TmeObstructionVerdict {
    let invasion_velocity = mmp_activity - ecm_synthesis;
    let h1 = match invasion_velocity > 0.0 {
        true => invasion_velocity / mmp_activity.max(f64::EPSILON),
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 173,
        name: "MMP Invasion Bound".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 > 0.0 {
            true => None,
            false => Some((ecm_synthesis, mmp_activity)),
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

pub fn astrocyte_reactivity_boundary(
    reactivity: f64,
    critical_threshold: f64,
) -> TmeObstructionVerdict {
    let h1 = match reactivity > critical_threshold {
        true => (reactivity - critical_threshold) / reactivity.max(f64::EPSILON),
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 174,
        name: "Astrocyte Reactivity Boundary".into(),
        h1_obstruction: h1,
        therapeutic_window: Some((0.0, critical_threshold)),
        is_tractable: reactivity <= critical_threshold,
    }
}

pub fn radiation_threshold(
    dose_gy: f64,
    alpha_tumor: f64, // Tumor radiosensitivity
    beta_tumor: f64,
    alpha_healthy: f64, // Healthy tissue radiosensitivity
    beta_healthy: f64,
) -> TmeObstructionVerdict {
    let tumor_kill = 1.0 - (-alpha_tumor * dose_gy - beta_tumor * dose_gy * dose_gy).exp();
    let healthy_damage = 1.0 - (-alpha_healthy * dose_gy - beta_healthy * dose_gy * dose_gy).exp();
    let therapeutic_ratio = match healthy_damage > f64::EPSILON {
        true => tumor_kill / healthy_damage,
        false => f64::INFINITY,
    };
    let h1 = match therapeutic_ratio < 1.0 {
        true => 1.0 - therapeutic_ratio,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 175,
        name: "Radiation Necrosis Threshold".into(),
        h1_obstruction: h1,
        therapeutic_window: match therapeutic_ratio >= 1.0 {
            true => Some((0.0, dose_gy)),
            false => None,
        },
        is_tractable: therapeutic_ratio >= 1.0,
    }
}

pub fn tam_polarization_limit(
    m1_fraction: f64,
    m2_fraction: f64,
    critical_ratio: f64,
) -> TmeObstructionVerdict {
    let ratio = match m2_fraction > f64::EPSILON {
        true => m1_fraction / m2_fraction,
        false => f64::INFINITY,
    };
    let h1 = match ratio < critical_ratio {
        true => (critical_ratio - ratio) / critical_ratio,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 176,
        name: "TAM Polarization Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: match ratio >= critical_ratio {
            true => Some((m1_fraction, m2_fraction)),
            false => None,
        },
        is_tractable: ratio >= critical_ratio,
    }
}

pub fn ion_channel_motility(
    membrane_potential_mv: f64, // Current membrane potential
    resting_potential_mv: f64,  // Normal resting potential (~-70 mV)
    volume_change_pct: f64,     // Cell volume change (%)
) -> TmeObstructionVerdict {
    let depolarization = (membrane_potential_mv - resting_potential_mv).abs();
    let motility_index = (depolarization / 30.0 + volume_change_pct / 20.0).min(1.0);
    let h1 = motility_index;
    TmeObstructionVerdict {
        bounty_id: 177,
        name: "Ion Channel Motility Dysregulation".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < 0.3 {
            true => Some((resting_potential_mv - 10.0, resting_potential_mv + 10.0)),
            false => None,
        },
        is_tractable: h1 < 0.3,
    }
}

pub fn hif1a_hypoxia_limit(
    po2_percent: f64,       // Tissue oxygen percentage
    hypoxia_threshold: f64, // Typically ~2%
) -> TmeObstructionVerdict {
    let h1 = match po2_percent < hypoxia_threshold {
        true => (hypoxia_threshold - po2_percent) / hypoxia_threshold,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 178,
        name: "HIF-1α Hypoxia Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: Some((hypoxia_threshold, 21.0)), // normoxia range
        is_tractable: po2_percent >= hypoxia_threshold,
    }
}

pub fn telomerase_stabilization(
    telomere_length_kb: f64, // Current telomere length (kb)
    critical_length_kb: f64, // Senescence threshold (~4-6 kb)
    telomerase_active: bool,
) -> TmeObstructionVerdict {
    let margin = telomere_length_kb - critical_length_kb;
    let h1 = match telomerase_active {
        true => match margin > 0.0 {
            true => margin / telomere_length_kb, // Immortalization active
            false => 0.0,
        },
        false => 0.0, // No telomerase = normal erosion
    };
    TmeObstructionVerdict {
        bounty_id: 179,
        name: "Telomerase Stabilization Limit".into(),
        h1_obstruction: h1,
        therapeutic_window: match telomerase_active {
            true => None, // No window while telomerase is active
            false => Some((critical_length_kb, telomere_length_kb)),
        },
        is_tractable: !telomerase_active,
    }
}

pub fn checkpoint_inhibitor_efficacy(
    tmb_mutations_per_mb: f64, // Tumor Mutational Burden
    m1_m2_ratio: f64,          // From B176
    treg_fraction: f64,        // Fraction of Tregs among TILs
    bbb_penetration: f64,      // Drug crossing BBB (0-1)
) -> TmeObstructionVerdict {
    let tmb_factor = match tmb_mutations_per_mb > 10.0 {
        true => 0.0,
        false => (10.0 - tmb_mutations_per_mb) / 10.0,
    };
    let tam_factor = match m1_m2_ratio > 1.0 {
        true => 0.0,
        false => 1.0 - m1_m2_ratio,
    };
    let treg_factor = treg_fraction.min(1.0);
    let bbb_factor = 1.0 - bbb_penetration.clamp(0.0, 1.0);

    let h1 = (tmb_factor + tam_factor + treg_factor + bbb_factor) / 4.0;

    TmeObstructionVerdict {
        bounty_id: 180,
        name: "Checkpoint Inhibitor Efficacy Boundary".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < 0.25 {
            true => Some((0.0, 1.0)),
            false => None,
        },
        is_tractable: h1 < 0.25,
    }
}

pub fn viral_vector_therapy_bound(
    infection_rate: f64,
    tumor_cell_count: f64,
    immune_clearance: f64,
    viral_decay: f64,
) -> TmeObstructionVerdict {
    let r0 = match immune_clearance + viral_decay > f64::EPSILON {
        true => infection_rate * tumor_cell_count / (immune_clearance + viral_decay),
        false => f64::INFINITY,
    };
    let h1 = match r0 < 1.0 {
        true => 1.0 - r0,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 181,
        name: "Viral Vector Therapy Bound".into(),
        h1_obstruction: h1,
        therapeutic_window: match r0 >= 1.0 {
            true => Some((1.0, r0)),
            false => None,
        },
        is_tractable: r0 >= 1.0,
    }
}

pub fn exosome_signaling_obstruction(
    initial_intensity: f64,
    clearance_rate: f64,
    circulation_velocity: f64,
    target_distance: f64,
) -> TmeObstructionVerdict {
    let effective_distance = match circulation_velocity > f64::EPSILON {
        true => clearance_rate * target_distance / circulation_velocity,
        false => f64::INFINITY,
    };
    let signal = initial_intensity * (-effective_distance).exp();
    let threshold = 0.01;
    let h1 = match signal < threshold {
        true => 1.0,
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 182,
        name: "Exosome Signaling Obstruction".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < f64::EPSILON {
            true => Some((0.0, target_distance)),
            false => None,
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

pub fn solid_stress_boundary(
    solid_stress_mmhg: f64,
    vessel_collapse_threshold: f64,
) -> TmeObstructionVerdict {
    let h1 = match solid_stress_mmhg > vessel_collapse_threshold {
        true => ((solid_stress_mmhg - vessel_collapse_threshold)
            / solid_stress_mmhg.max(f64::EPSILON))
        .min(1.0),
        false => 0.0,
    };
    TmeObstructionVerdict {
        bounty_id: 183,
        name: "Solid Stress Vessel Collapse".into(),
        h1_obstruction: h1,
        therapeutic_window: Some((0.0, vessel_collapse_threshold)),
        is_tractable: solid_stress_mmhg <= vessel_collapse_threshold,
    }
}

pub fn autophagy_regulation_limit(
    autophagy_flux: f64,
    survival_low: f64,
    survival_high: f64,
) -> TmeObstructionVerdict {
    let h1 = match (
        autophagy_flux < survival_low,
        autophagy_flux > survival_high,
    ) {
        (true, _) => 0.0, // Below survival → apoptosis (therapeutic!)
        (_, true) => 0.0, // Above survival → autophagic death (therapeutic!)
        (false, false) => {
            let mid = (survival_low + survival_high) / 2.0;
            let range = survival_high - survival_low;
            1.0 - (2.0 * (autophagy_flux - mid).abs() / range)
        }
    };
    TmeObstructionVerdict {
        bounty_id: 184,
        name: "Autophagy Regulation Limit".into(),
        h1_obstruction: h1.max(0.0),
        therapeutic_window: Some((survival_high, f64::INFINITY)),
        is_tractable: autophagy_flux < survival_low || autophagy_flux > survival_high,
    }
}

pub fn gbm_reprogramming_bound(
    reprogramming_energy: f64,
    epigenetic_barrier: f64,
    lock_count: usize,
) -> TmeObstructionVerdict {
    let per_lock_cost = epigenetic_barrier / lock_count.max(1) as f64;
    let locks_overcome = (reprogramming_energy / per_lock_cost).floor() as usize;
    let h1 = match locks_overcome >= lock_count {
        true => 0.0,
        false => (lock_count - locks_overcome) as f64 / lock_count as f64,
    };
    TmeObstructionVerdict {
        bounty_id: 185,
        name: "GBM-to-Astrocyte Reprogramming Bound".into(),
        h1_obstruction: h1,
        therapeutic_window: match h1 < f64::EPSILON {
            true => Some((epigenetic_barrier, reprogramming_energy)),
            false => None,
        },
        is_tractable: h1 < f64::EPSILON,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ev_within_range() {
        let v = ev_communication_limit(1.0, 10.0, 5.0);
        assert!(v.is_tractable, "Within 3λ: signal is above threshold");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_ev_beyond_range() {
        let v = ev_communication_limit(1.0, 1.0, 50.0);
        assert!(!v.is_tractable, "50x mean free path: signal lost");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_mmp_invasion_halted() {
        let v = mmp_invasion_bound(0.3, 0.5);
        assert!(v.is_tractable, "ECM synthesis > MMP: invasion halted");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_mmp_invasion_active() {
        let v = mmp_invasion_bound(0.8, 0.2);
        assert!(!v.is_tractable, "MMP > ECM: invasion active");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_radiation_therapeutic_window() {
        let v = radiation_threshold(2.0, 0.3, 0.03, 0.1, 0.01);
        assert!(
            v.therapeutic_ratio_viable(),
            "Tumor α > Healthy α: therapeutic ratio > 1"
        );
    }

    #[test]
    fn test_tam_immunosuppressed() {
        let v = tam_polarization_limit(0.2, 0.8, 0.5);
        assert!(!v.is_tractable, "M1/M2 < critical: immunosuppressed");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_hif1a_normoxia() {
        let v = hif1a_hypoxia_limit(10.0, 2.0);
        assert!(v.is_tractable, "10% O₂ > 2% threshold: normoxia");
        assert_eq!(v.h1_obstruction, 0.0);
    }

    #[test]
    fn test_hif1a_hypoxia() {
        let v = hif1a_hypoxia_limit(0.5, 2.0);
        assert!(!v.is_tractable, "0.5% O₂ < 2%: severe hypoxia");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_telomerase_immortalized() {
        let v = telomerase_stabilization(8.0, 5.0, true);
        assert!(
            !v.is_tractable,
            "Telomerase active: immortalization barrier"
        );
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_viral_vector_subcritical() {
        let v = viral_vector_therapy_bound(0.001, 1000.0, 5.0, 2.0);
        assert!(
            !v.is_tractable,
            "R₀ < 1: virus cleared before therapeutic effect"
        );
    }

    #[test]
    fn test_solid_stress_vessel_collapse() {
        let v = solid_stress_boundary(15.0, 8.0);
        assert!(!v.is_tractable, "15 mmHg > 8 mmHg: vessels collapsed");
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_gbm_reprogramming_partial() {
        let v = gbm_reprogramming_bound(5.0, 20.0, 10);
        assert!(!v.is_tractable, "Only overcame 2/10 epigenetic locks");
        assert!(v.h1_obstruction > 0.0);
    }
}

impl TmeObstructionVerdict {
    fn therapeutic_ratio_viable(&self) -> bool {
        self.is_tractable
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__tumor_microenvironment.rs
