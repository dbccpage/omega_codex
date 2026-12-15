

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
