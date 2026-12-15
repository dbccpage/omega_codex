
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReceptorType {
    Glp1R,     // GLP-1 Receptor
    GipR,      // GIP Receptor
    GlucagonR, // Glucagon Receptor
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReceptorDomain {
    pub receptor: ReceptorType,
    pub domain_name: String,
    pub area: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MolecularSection {
    pub drug_name: String,
    pub contact_residues: Vec<String>,
    pub complementarity: u64,
}

#[derive(Debug, Clone)]
pub struct BindingAffinity {
    pub drug: String,
    pub receptor: ReceptorType,
    pub kd_nm: f64,
    pub gluing_strength: f64,
}

pub fn compute_binding_affinity(
    section: &MolecularSection,
    domain: &ReceptorDomain,
) -> BindingAffinity {
    let raw_strength = section.complementarity as f64 / domain.area.max(1) as f64;
    let gluing = raw_strength * 10.0; // Scale to biologically relevant range
    let kd = 10.0_f64.powf(-gluing);

    BindingAffinity {
        drug: section.drug_name.clone(),
        receptor: domain.receptor.clone(),
        kd_nm: kd * 1e9, // Convert to nM
        gluing_strength: gluing,
    }
}

#[derive(Debug, Clone)]
pub struct AgonistProfile {
    pub drug_name: String,
    pub affinities: BTreeMap<ReceptorType, BindingAffinity>,
}

pub fn analyze_multi_agonism(profile: &AgonistProfile) -> MultiAgonismVerdict {
    let receptor_count = profile.affinities.len();
    let total_gluing: f64 = profile.affinities.values().map(|a| a.gluing_strength).sum();

    let max_individual: f64 = profile
        .affinities
        .values()
        .map(|a| a.gluing_strength)
        .fold(0.0_f64, f64::max);

    let synergy_ratio = match max_individual > 0.0 {
        true => total_gluing / (max_individual * receptor_count as f64),
        false => 0.0,
    };

    let agonism_type = match receptor_count {
        1 => AgonismType::Single,
        2 => AgonismType::Dual,
        3 => AgonismType::Triple,
        n => AgonismType::Multi(n),
    };

    MultiAgonismVerdict {
        drug_name: profile.drug_name.clone(),
        agonism_type,
        receptor_count,
        total_gluing_strength: total_gluing,
        synergy_ratio,
        is_superadditive: synergy_ratio > 1.0,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AgonismType {
    Single,
    Dual,
    Triple,
    Multi(usize),
}

#[derive(Debug, Clone)]
pub struct MultiAgonismVerdict {
    pub drug_name: String,
    pub agonism_type: AgonismType,
    pub receptor_count: usize,
    pub total_gluing_strength: f64,
    pub synergy_ratio: f64,
    pub is_superadditive: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CleavageSite {
    pub position: usize,
    pub enzyme: String,
}

#[derive(Debug, Clone)]
pub struct TopologicalShield {
    pub shield_type: String,
    pub sites_shielded: Vec<CleavageSite>,
    pub coverage: f64,
}

pub fn compute_shield_effectiveness(
    total_sites: &[CleavageSite],
    shield: &TopologicalShield,
) -> ShieldVerdict {
    let shielded_count = shield.sites_shielded.len();
    let total = total_sites.len();
    let coverage = shielded_count as f64 / total.max(1) as f64;

    ShieldVerdict {
        total_cleavage_sites: total,
        sites_shielded: shielded_count,
        coverage,
        is_resistant: coverage > 0.9,
        restriction_to_site_empty: coverage > 0.9,
    }
}

#[derive(Debug, Clone)]
pub struct ShieldVerdict {
    pub total_cleavage_sites: usize,
    pub sites_shielded: usize,
    pub coverage: f64,
    pub is_resistant: bool,
    pub restriction_to_site_empty: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BarrierState {
    Sealed,
    Open,
}

pub fn snac_absorption(
    barrier_initial: BarrierState,
    snac_present: bool,
    time_since_snac: f64,
    absorption_window: f64,
) -> AbsorptionVerdict {
    let barrier_open = snac_present && time_since_snac < absorption_window;
    let peptide_traverses = barrier_open;
    let resealed = !snac_present || time_since_snac >= absorption_window;

    AbsorptionVerdict {
        barrier_state: match barrier_open {
            true => BarrierState::Open,
            false => BarrierState::Sealed,
        },
        peptide_absorbed: peptide_traverses,
        resealed,
        transient_window: absorption_window,
    }
}

#[derive(Debug, Clone)]
pub struct AbsorptionVerdict {
    pub barrier_state: BarrierState,
    pub peptide_absorbed: bool,
    pub resealed: bool,
    pub transient_window: f64,
}

pub fn compute_reservoir_halflife(
    k_off: f64,
    initial_bound_fraction: f64,
    therapeutic_threshold: f64,
) -> ReservoirVerdict {
    let half_life = match k_off > 0.0 {
        true => (2.0_f64).ln() / k_off,
        false => f64::INFINITY,
    };

    let time_above = match k_off > 0.0 && initial_bound_fraction > therapeutic_threshold {
        true => (initial_bound_fraction / therapeutic_threshold).ln() / k_off,
        false => 0.0,
    };

    ReservoirVerdict {
        half_life_hours: half_life,
        initial_bound_fraction,
        time_above_threshold_hours: time_above,
        extended: half_life > 24.0, // Extended = longer than daily dosing
    }
}

#[derive(Debug, Clone)]
pub struct ReservoirVerdict {
    pub half_life_hours: f64,
    pub initial_bound_fraction: f64,
    pub time_above_threshold_hours: f64,
    pub extended: bool,
}

pub fn hunger_curvature_reduction(
    baseline_curvature: f64,
    glp1r_efficacy: f64,
) -> CurvatureVerdict {
    let reduced = baseline_curvature * (1.0 - glp1r_efficacy.min(1.0));

    CurvatureVerdict {
        baseline_curvature,
        reduced_curvature: reduced,
        reduction_ratio: 1.0 - (reduced / baseline_curvature.max(1e-10)),
        satiety_achieved: reduced < 0.3 * baseline_curvature,
    }
}

#[derive(Debug, Clone)]
pub struct CurvatureVerdict {
    pub baseline_curvature: f64,
    pub reduced_curvature: f64,
    pub reduction_ratio: f64,
    pub satiety_achieved: bool,
}

pub fn vascular_h1_repair(baseline_h1: f64, anti_inflammatory_efficacy: f64) -> VascularVerdict {
    let repaired_h1 = baseline_h1 * (1.0 - anti_inflammatory_efficacy.min(1.0));

    VascularVerdict {
        baseline_h1,
        repaired_h1,
        repair_fraction: 1.0 - (repaired_h1 / baseline_h1.max(1e-10)),
        integrity_restored: repaired_h1 < 0.1,
    }
}

#[derive(Debug, Clone)]
pub struct VascularVerdict {
    pub baseline_h1: f64,
    pub repaired_h1: f64,
    pub repair_fraction: f64,
    pub integrity_restored: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_semaglutide_binding() {
        let section = MolecularSection {
            drug_name: "semaglutide".into(),
            contact_residues: vec!["His7".into(), "Glu9".into(), "Phe28".into()],
            complementarity: 85,
        };
        let domain = ReceptorDomain {
            receptor: ReceptorType::Glp1R,
            domain_name: "extracellular_domain".into(),
            area: 100,
        };
        let affinity = compute_binding_affinity(&section, &domain);
        assert!(
            affinity.gluing_strength > 0.0,
            "Positive gluing strength for complementary section"
        );
        assert!(affinity.kd_nm > 0.0, "Finite Kd");
    }

    #[test]
    fn test_dual_agonism_tirzepatide() {
        let mut affinities = BTreeMap::new();
        affinities.insert(
            ReceptorType::GipR,
            BindingAffinity {
                drug: "tirzepatide".into(),
                receptor: ReceptorType::GipR,
                kd_nm: 0.5,
                gluing_strength: 9.3,
            },
        );
        affinities.insert(
            ReceptorType::Glp1R,
            BindingAffinity {
                drug: "tirzepatide".into(),
                receptor: ReceptorType::Glp1R,
                kd_nm: 1.2,
                gluing_strength: 8.9,
            },
        );
        let profile = AgonistProfile {
            drug_name: "tirzepatide".into(),
            affinities,
        };
        let v = analyze_multi_agonism(&profile);
        assert_eq!(v.agonism_type, AgonismType::Dual);
        assert_eq!(v.receptor_count, 2);
    }

    #[test]
    fn test_triple_agonism_retatrutide() {
        let mut affinities = BTreeMap::new();
        affinities.insert(
            ReceptorType::GipR,
            BindingAffinity {
                drug: "retatrutide".into(),
                receptor: ReceptorType::GipR,
                kd_nm: 0.8,
                gluing_strength: 9.1,
            },
        );
        affinities.insert(
            ReceptorType::Glp1R,
            BindingAffinity {
                drug: "retatrutide".into(),
                receptor: ReceptorType::Glp1R,
                kd_nm: 1.5,
                gluing_strength: 8.8,
            },
        );
        affinities.insert(
            ReceptorType::GlucagonR,
            BindingAffinity {
                drug: "retatrutide".into(),
                receptor: ReceptorType::GlucagonR,
                kd_nm: 3.0,
                gluing_strength: 8.5,
            },
        );
        let profile = AgonistProfile {
            drug_name: "retatrutide".into(),
            affinities,
        };
        let v = analyze_multi_agonism(&profile);
        assert_eq!(
            v.agonism_type,
            AgonismType::Triple,
            "Retatrutide = triple natural transformation"
        );
    }

    #[test]
    fn test_dpp4_resistance() {
        let sites = vec![
            CleavageSite {
                position: 2,
                enzyme: "DPP-4".into(),
            },
            CleavageSite {
                position: 8,
                enzyme: "NEP".into(),
            },
        ];
        let shield = TopologicalShield {
            shield_type: "C-18_fatty_acid".into(),
            sites_shielded: sites.clone(),
            coverage: 1.0,
        };
        let v = compute_shield_effectiveness(&sites, &shield);
        assert!(v.is_resistant, "Full shield → DPP-4 resistant");
        assert!(v.restriction_to_site_empty, "ρ(S) = ∅ at cleavage site");
    }

    #[test]
    fn test_snac_opens_barrier() {
        let v = snac_absorption(BarrierState::Sealed, true, 10.0, 30.0);
        assert_eq!(
            v.barrier_state,
            BarrierState::Open,
            "SNAC opens the epithelial barrier"
        );
        assert!(v.peptide_absorbed, "Peptide traverses during open window");
    }

    #[test]
    fn test_barrier_reseals() {
        let v = snac_absorption(BarrierState::Sealed, true, 60.0, 30.0);
        assert_eq!(
            v.barrier_state,
            BarrierState::Sealed,
            "Barrier re-seals after window closes"
        );
        assert!(v.resealed);
    }

    #[test]
    fn test_albumin_half_life_extension() {
        let k_off = (2.0_f64).ln() / 168.0;
        let v = compute_reservoir_halflife(k_off, 0.99, 0.01);
        assert!(
            (v.half_life_hours - 168.0).abs() < 1.0,
            "Half-life ≈ 168h (weekly)"
        );
        assert!(v.extended, "Extended half-life");
    }

    #[test]
    fn test_hunger_reduction() {
        let v = hunger_curvature_reduction(1.0, 0.8);
        assert!(
            v.reduced_curvature < 0.3,
            "80% efficacy reduces curvature below 0.3"
        );
        assert!(v.satiety_achieved);
    }

    #[test]
    fn test_vascular_repair() {
        let v = vascular_h1_repair(1.0, 0.95);
        assert!(
            v.repaired_h1 < 0.1,
            "95% anti-inflammatory efficacy repairs H¹"
        );
        assert!(v.integrity_restored);
    }
}
