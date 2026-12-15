
use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq)]
pub struct MembraneState {
    pub id: String,
    pub topology: MembraneTopology,
    pub curvature: MembraneCurvature,
    pub area_nm2: f64,
    pub thickness_nm: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MembraneTopology {
    pub genus: u32,
    pub boundary_count: u32,
    pub euler_char: i32,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MembraneCurvature {
    pub mean_curvature: f64,
    pub gaussian_curvature: f64,
    pub spontaneous_curvature: f64,
    pub bending_rigidity_kt: f64,
    pub gaussian_modulus_kt: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CurvatureEnergy {
    pub bending_energy_kt: f64,
    pub gaussian_energy_kt: f64,
    pub total_energy_kt: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TopologicalTransition {
    Budding { bud_diameter_nm: u64 },
    Fission,
    Fusion,
    Endocytosis { vesicle_size_nm: u64 },
    Exocytosis { vesicle_size_nm: u64 },
    PoreFormation { pore_diameter_nm: u64 },
    Tubulation { tube_radius_nm: u64 },
}

#[derive(Debug, Clone, PartialEq)]
pub struct TransitionVerdict {
    pub is_feasible: bool,
    pub energy_barrier_kt: f64,
    pub euler_char_change: i32,
    pub genus_change: i32,
    pub boundary_change: i32,
    pub description: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LipidSpecies {
    pub name: String,
    pub intrinsic_curvature: f64,
    pub mole_fraction: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LipidComposition {
    pub species: Vec<LipidSpecies>,
    pub leaflet_asymmetry: f64,
}

pub fn compute_helfrich_energy(state: &MembraneState) -> CurvatureEnergy {
    let curv = &state.curvature;
    let area = state.area_nm2;

    let curvature_deviation = curv.mean_curvature - curv.spontaneous_curvature;
    let bending = 0.5 * curv.bending_rigidity_kt * curvature_deviation.powi(2) * area;

    let chi = state.topology.euler_char as f64;
    let gaussian = curv.gaussian_modulus_kt * 2.0 * PI * chi;

    CurvatureEnergy {
        bending_energy_kt: bending,
        gaussian_energy_kt: gaussian,
        total_energy_kt: bending + gaussian,
    }
}

pub fn analyze_transition(
    initial: &MembraneState,
    transition: &TopologicalTransition,
) -> TransitionVerdict {
    let kappa = initial.curvature.bending_rigidity_kt;
    let kappa_g = initial.curvature.gaussian_modulus_kt;

    let (genus_change, boundary_change, barrier, description) = match transition {
        TopologicalTransition::Budding { bud_diameter_nm } => {
            let r = *bud_diameter_nm as f64 / 2.0;
            let h_bud = 1.0 / r;
            let delta_e = 0.5 * kappa * h_bud.powi(2) * 4.0 * PI * r.powi(2);
            (
                0,
                0,
                delta_e,
                format!("Bud formation (d={}nm)", bud_diameter_nm),
            )
        }
        TopologicalTransition::Fission => {
            let neck_barrier = 8.0 * PI * kappa; // ~20kT for kappa=20kT
            let gaussian_change = 4.0 * PI * kappa_g.abs();
            (
                0,
                1,
                neck_barrier + gaussian_change,
                "Membrane fission".into(),
            )
        }
        TopologicalTransition::Fusion => {
            let stalk_barrier = 15.0 * PI * kappa; // ~40kT for kappa=20kT
            let gaussian_gain = -4.0 * PI * kappa_g;
            (
                0,
                -1,
                stalk_barrier + gaussian_gain.max(0.0),
                "Membrane fusion".into(),
            )
        }
        TopologicalTransition::Endocytosis { vesicle_size_nm } => {
            let r = *vesicle_size_nm as f64 / 2.0;
            let coat_energy = 0.5 * kappa * (1.0 / r).powi(2) * 4.0 * PI * r.powi(2);
            let fission_barrier = 8.0 * PI * kappa;
            (
                0,
                1,
                coat_energy + fission_barrier,
                format!("Endocytosis ({}nm vesicle)", vesicle_size_nm),
            )
        }
        TopologicalTransition::Exocytosis { vesicle_size_nm } => {
            let fusion_barrier = 15.0 * PI * kappa;
            (
                0,
                -1,
                fusion_barrier,
                format!("Exocytosis ({}nm vesicle)", vesicle_size_nm),
            )
        }
        TopologicalTransition::PoreFormation { pore_diameter_nm } => {
            let r = *pore_diameter_nm as f64 / 2.0;
            let edge_energy = 2.0 * PI * r * 10.0; // Line tension ~10 kT/nm
            (
                0,
                1,
                edge_energy,
                format!("Pore formation (d={}nm)", pore_diameter_nm),
            )
        }
        TopologicalTransition::Tubulation { tube_radius_nm } => {
            let r = *tube_radius_nm as f64;
            let length_estimate = 100.0; // nm
            let tube_energy = PI * kappa / r * length_estimate;
            (
                0,
                0,
                tube_energy,
                format!("Tubulation (r={}nm)", tube_radius_nm),
            )
        }
    };

    let euler_change = -2 * genus_change - boundary_change;

    let is_feasible = barrier < 100.0; // Upper limit for biological processes

    TransitionVerdict {
        is_feasible,
        energy_barrier_kt: barrier,
        euler_char_change: euler_change,
        genus_change,
        boundary_change,
        description,
    }
}

pub fn compute_spontaneous_curvature(composition: &LipidComposition) -> f64 {
    composition
        .species
        .iter()
        .map(|lipid| {
            lipid.mole_fraction * lipid.intrinsic_curvature * composition.leaflet_asymmetry
        })
        .sum()
}

pub fn optimal_vesicle_radius(curvature: &MembraneCurvature) -> VesicleOptimum {
    let h0 = curvature.spontaneous_curvature;

    let (optimal_radius, is_stable) = match h0 > 1e-6 {
        true => (1.0 / h0, true),
        false => (f64::INFINITY, false), // Flat membrane preferred
    };

    let min_energy = match is_stable {
        true => 4.0 * PI * curvature.gaussian_modulus_kt,
        false => 0.0, // Flat membrane
    };

    VesicleOptimum {
        optimal_radius_nm: optimal_radius,
        is_stable_vesicle: is_stable,
        minimum_energy_kt: min_energy,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct VesicleOptimum {
    pub optimal_radius_nm: f64,
    pub is_stable_vesicle: bool,
    pub minimum_energy_kt: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MembraneTension {
    pub base_state: MembraneState,
    pub tension_mn_per_m: f64,
    pub area_expansion_fraction: f64,
}

pub fn analyze_membrane_tension(tension: &MembraneTension) -> TensionVerdict {
    let area_expansion_modulus = 250.0; // mN/m (typical value)
    let critical_tension = 10.0; // mN/m
    let critical_expansion = 0.03; // 3%

    let near_rupture = tension.tension_mn_per_m > critical_tension * 0.8
        || tension.area_expansion_fraction > critical_expansion * 0.8;

    let will_rupture = tension.tension_mn_per_m > critical_tension
        || tension.area_expansion_fraction > critical_expansion;

    let stretch_energy = 0.5
        * area_expansion_modulus
        * tension.area_expansion_fraction.powi(2)
        * tension.base_state.area_nm2
        * 1e-18; // Convert to consistent units

    TensionVerdict {
        is_under_tension: tension.tension_mn_per_m > 0.01,
        near_rupture_threshold: near_rupture,
        will_rupture: will_rupture,
        stretching_energy_kt: stretch_energy / 4.11e-21, // Convert J to kT at 300K
        critical_tension_mn_m: critical_tension,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct TensionVerdict {
    pub is_under_tension: bool,
    pub near_rupture_threshold: bool,
    pub will_rupture: bool,
    pub stretching_energy_kt: f64,
    pub critical_tension_mn_m: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CurvatureSensor {
    pub name: String,
    pub preferred_curvature: f64,
    pub sensitivity: f64,
    pub is_curvature_inducer: bool,
}

pub fn analyze_curvature_sensing(
    membrane_curvature: f64,
    sensor: &CurvatureSensor,
) -> CurvatureSensingVerdict {
    let curvature_match = (membrane_curvature - sensor.preferred_curvature).abs();
    let binding_affinity = (-sensor.sensitivity * curvature_match.powi(2)).exp();

    let is_recruited = binding_affinity > 0.5;

    let induced_curvature = match sensor.is_curvature_inducer && is_recruited {
        true => sensor.preferred_curvature * binding_affinity,
        false => 0.0,
    };

    CurvatureSensingVerdict {
        curvature_match_nm: curvature_match,
        binding_affinity_normalized: binding_affinity,
        is_recruited,
        induced_curvature_nm: induced_curvature,
        positive_feedback: sensor.is_curvature_inducer && is_recruited,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CurvatureSensingVerdict {
    pub curvature_match_nm: f64,
    pub binding_affinity_normalized: f64,
    pub is_recruited: bool,
    pub induced_curvature_nm: f64,
    pub positive_feedback: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LipidRaft {
    pub id: String,
    pub diameter_nm: f64,
    pub cholesterol_fraction: f64,
    pub sphingomyelin_fraction: f64,
    pub is_liquid_ordered: bool,
}

pub fn analyze_lipid_raft(raft: &LipidRaft) -> RaftVerdict {
    let line_tension_pn = 0.5; // pN (typical value)
    let perimeter_nm = PI * raft.diameter_nm;

    let line_energy_kt = line_tension_pn * perimeter_nm * 1e-12 / 4.11e-21; // pN*nm to kT

    let is_stable = raft.cholesterol_fraction > 0.25
        && raft.sphingomyelin_fraction > 0.15
        && raft.is_liquid_ordered;

    let characteristic_size_nm = 50.0; // nm (typical)
    let size_optimal = (raft.diameter_nm - characteristic_size_nm).abs() < 30.0;

    RaftVerdict {
        line_energy_kt,
        perimeter_nm,
        is_stable_raft: is_stable,
        size_optimal,
        line_tension_pn,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct RaftVerdict {
    pub line_energy_kt: f64,
    pub perimeter_nm: f64,
    pub is_stable_raft: bool,
    pub size_optimal: bool,
    pub line_tension_pn: f64,
}

pub fn spherical_vesicle(radius_nm: f64, kappa_kt: f64) -> MembraneState {
    let area = 4.0 * PI * radius_nm.powi(2);
    let h = 1.0 / radius_nm;
    let k = 1.0 / radius_nm.powi(2);

    MembraneState {
        id: format!("vesicle_r{:.0}", radius_nm),
        topology: MembraneTopology {
            genus: 0,
            boundary_count: 0, // Closed surface
            euler_char: 2,     // chi(S^2) = 2
        },
        curvature: MembraneCurvature {
            mean_curvature: h,
            gaussian_curvature: k,
            spontaneous_curvature: 0.0,
            bending_rigidity_kt: kappa_kt,
            gaussian_modulus_kt: -0.8 * kappa_kt, // Typical ratio
        },
        area_nm2: area,
        thickness_nm: 4.0, // Typical bilayer thickness
    }
}

pub fn pc_lipid(fraction: f64) -> LipidSpecies {
    LipidSpecies {
        name: "PC".into(),
        intrinsic_curvature: 0.0, // Cylindrical
        mole_fraction: fraction,
    }
}

pub fn pe_lipid(fraction: f64) -> LipidSpecies {
    LipidSpecies {
        name: "PE".into(),
        intrinsic_curvature: -0.03,
        mole_fraction: fraction,
    }
}

pub fn lyso_pc_lipid(fraction: f64) -> LipidSpecies {
    LipidSpecies {
        name: "Lyso-PC".into(),
        intrinsic_curvature: 0.05,
        mole_fraction: fraction,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spherical_vesicle_energy() {
        let vesicle = spherical_vesicle(50.0, 20.0); // 50nm radius, 20kT rigidity
        let energy = compute_helfrich_energy(&vesicle);

        assert!(
            energy.bending_energy_kt > 100.0 && energy.bending_energy_kt < 150.0,
            "Bending energy in expected range"
        );

        assert!(
            energy.gaussian_energy_kt < 0.0,
            "Gaussian modulus is negative"
        );
    }

    #[test]
    fn test_fission_barrier() {
        let membrane = spherical_vesicle(100.0, 20.0);
        let verdict = analyze_transition(&membrane, &TopologicalTransition::Fission);

        assert!(verdict.is_feasible, "Fission should be feasible");
        assert!(
            verdict.energy_barrier_kt > 20.0 && verdict.energy_barrier_kt < 100.0,
            "Fission barrier ~20-60 kT"
        );
        assert_eq!(verdict.boundary_change, 1, "Fission adds one boundary");
    }

    #[test]
    fn test_fusion_barrier() {
        let membrane = spherical_vesicle(50.0, 20.0);
        let verdict = analyze_transition(&membrane, &TopologicalTransition::Fusion);

        assert!(verdict.boundary_change == -1, "Fusion removes one boundary");
        assert!(
            verdict.energy_barrier_kt > 40.0,
            "Fusion has higher barrier than fission"
        );
    }

    #[test]
    fn test_spontaneous_curvature() {
        let composition = LipidComposition {
            species: vec![pc_lipid(0.6), pe_lipid(0.3), lyso_pc_lipid(0.1)],
            leaflet_asymmetry: 0.5, // Moderate asymmetry
        };

        let h0 = compute_spontaneous_curvature(&composition);
        assert!(
            h0 < 0.0,
            "PE-enriched membrane has negative spontaneous curvature"
        );
    }

    #[test]
    fn test_optimal_vesicle_radius() {
        let mut curv = MembraneCurvature {
            mean_curvature: 0.0,
            gaussian_curvature: 0.0,
            spontaneous_curvature: 0.02, // H_0 = 0.02 nm^{-1}
            bending_rigidity_kt: 20.0,
            gaussian_modulus_kt: -16.0,
        };

        let opt = optimal_vesicle_radius(&curv);
        assert!(
            (opt.optimal_radius_nm - 50.0).abs() < 0.1,
            "R_opt = 1/H_0 = 50nm"
        );
        assert!(opt.is_stable_vesicle);

        curv.spontaneous_curvature = 0.0;
        let opt_flat = optimal_vesicle_radius(&curv);
        assert!(!opt_flat.is_stable_vesicle, "No stable vesicle for H_0=0");
    }

    #[test]
    fn test_membrane_tension() {
        let membrane = spherical_vesicle(100.0, 20.0);
        let tension = MembraneTension {
            base_state: membrane,
            tension_mn_per_m: 8.0, // Near critical
            area_expansion_fraction: 0.02,
        };

        let verdict = analyze_membrane_tension(&tension);
        assert!(verdict.near_rupture_threshold, "8 mN/m is near rupture");
        assert!(!verdict.will_rupture, "But not quite at rupture yet");
    }

    #[test]
    fn test_curvature_sensing() {
        let bar_domain = CurvatureSensor {
            name: "BAR".into(),
            preferred_curvature: 0.1, // Prefers highly curved regions
            sensitivity: 100.0,
            is_curvature_inducer: true,
        };

        let verdict_match = analyze_curvature_sensing(0.1, &bar_domain);
        assert!(
            verdict_match.binding_affinity_normalized > 0.9,
            "Good curvature match"
        );
        assert!(verdict_match.is_recruited);
        assert!(verdict_match.positive_feedback);

        let verdict_poor = analyze_curvature_sensing(0.01, &bar_domain);
        assert!(
            verdict_poor.binding_affinity_normalized < 0.5,
            "Poor curvature match"
        );
    }

    #[test]
    fn test_lipid_raft() {
        let raft = LipidRaft {
            id: "raft1".into(),
            diameter_nm: 40.0,
            cholesterol_fraction: 0.35,
            sphingomyelin_fraction: 0.25,
            is_liquid_ordered: true,
        };

        let verdict = analyze_lipid_raft(&raft);
        assert!(verdict.is_stable_raft, "High chol/SM = stable raft");
        assert!(verdict.line_energy_kt > 0.0, "Line energy is positive");
    }

    #[test]
    fn test_endocytosis_transition() {
        let membrane = spherical_vesicle(1000.0, 20.0); // Large cell membrane
        let verdict = analyze_transition(
            &membrane,
            &TopologicalTransition::Endocytosis {
                vesicle_size_nm: 100,
            },
        );

        assert!(verdict.is_feasible);
        assert_eq!(verdict.boundary_change, 1, "Creates internal vesicle");
    }
}
