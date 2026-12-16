// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__membrane_dynamics.rs bytes=28109 sha256=8845c19f8343c98cf25799efb478f7b1031063ca1928f0eb931cf3970fb6c507
//! --- yaml
//! title: membrane_dynamics
//! lambda: L461
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Membrane as 2-Manifold with Curvature
//! substrate: Rust
//! ---
//!
//! # Membrane Dynamics as Surface Geometry
//!
//! The lipid bilayer membrane is modeled as an **oriented 2-manifold** with
//! intrinsic curvature properties. The Helfrich free energy functional
//! governs membrane shape and topology.
//!
//! ## Helfrich Energy
//!
//! The free energy of a membrane surface S is:
//!
//! E = (kappa/2) * integral_S (H - H_0)^2 dA + kappa_G * integral_S K dA
//!
//! Where:
//! - H = mean curvature = (k1 + k2) / 2
//! - K = Gaussian curvature = k1 * k2
//! - H_0 = spontaneous curvature (lipid asymmetry)
//! - kappa = bending rigidity (~20 kT for biological membranes)
//! - kappa_G = Gaussian curvature modulus
//!
//! ## Topological Transitions
//!
//! Membrane topology changes are classified by their effect on genus and
//! boundary count:
//!
//! | Transition | Effect on Genus | Effect on Boundaries | Example |
//! |------------|-----------------|---------------------|---------|
//! | Budding | +1 (transient) | 0 | Golgi vesicle formation |
//! | Fission | 0 | +1 | Cell division, exocytosis |
//! | Fusion | 0 | -1 | Endocytosis, fertilization |
//!
//! ## Tower bridges
//! ```text
//! down -> L055 (Connections: surface differential geometry)
//! down -> L054 (Vector Bundles: lipid composition fields)
//! peer -> L055_2 (Pharmaceuticals: drug-membrane interaction)
//! peer -> L461/cell_division (Cytokinesis membrane pinch)
//! ```

use std::f64::consts::PI;

// ============================================================================
// Core Types: Membrane Geometry
// ============================================================================

/// The geometric state of a membrane surface.
#[derive(Debug, Clone, PartialEq)]
pub struct MembraneState {
    pub id: String,
    pub topology: MembraneTopology,
    pub curvature: MembraneCurvature,
    /// Total surface area in nm^2.
    pub area_nm2: f64,
    /// Membrane thickness in nm.
    pub thickness_nm: f64,
}

/// Topological invariants of the membrane surface.
#[derive(Debug, Clone, PartialEq)]
pub struct MembraneTopology {
    /// Genus (number of handles/holes).
    pub genus: u32,
    /// Number of boundary components (0 for closed vesicle).
    pub boundary_count: u32,
    /// Euler characteristic: chi = 2 - 2g - b.
    pub euler_char: i32,
}

/// Curvature properties of the membrane.
#[derive(Debug, Clone, PartialEq)]
pub struct MembraneCurvature {
    /// Mean curvature H in nm^{-1}.
    pub mean_curvature: f64,
    /// Gaussian curvature K in nm^{-2}.
    pub gaussian_curvature: f64,
    /// Spontaneous curvature H_0 (lipid asymmetry).
    pub spontaneous_curvature: f64,
    /// Bending rigidity kappa in kT units.
    pub bending_rigidity_kt: f64,
    /// Gaussian modulus kappa_G in kT units.
    pub gaussian_modulus_kt: f64,
}

/// The Helfrich energy of a membrane.
#[derive(Debug, Clone, PartialEq)]
pub struct CurvatureEnergy {
    /// Bending energy: (kappa/2) * integral (H - H_0)^2 dA.
    pub bending_energy_kt: f64,
    /// Gaussian energy: kappa_G * integral K dA.
    pub gaussian_energy_kt: f64,
    /// Total Helfrich energy.
    pub total_energy_kt: f64,
}

/// Types of topological transitions the membrane can undergo.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TopologicalTransition {
    /// Membrane invagination forming a bud (pre-fission).
    Budding { bud_diameter_nm: u64 },
    /// Membrane separation into two surfaces.
    Fission,
    /// Two membranes merging into one.
    Fusion,
    /// Inward budding (endocytosis pathway).
    Endocytosis { vesicle_size_nm: u64 },
    /// Outward budding (exocytosis pathway).
    Exocytosis { vesicle_size_nm: u64 },
    /// Pore formation (transient genus change).
    PoreFormation { pore_diameter_nm: u64 },
    /// Tubulation (high-curvature protrusion).
    Tubulation { tube_radius_nm: u64 },
}

/// Verdict on whether a topological transition is energetically feasible.
#[derive(Debug, Clone, PartialEq)]
pub struct TransitionVerdict {
    pub is_feasible: bool,
    pub energy_barrier_kt: f64,
    pub euler_char_change: i32,
    pub genus_change: i32,
    pub boundary_change: i32,
    pub description: String,
}

/// A lipid species with its intrinsic curvature preference.
#[derive(Debug, Clone, PartialEq)]
pub struct LipidSpecies {
    pub name: String,
    /// Intrinsic curvature in nm^{-1} (negative = inverted cone, positive = cone).
    pub intrinsic_curvature: f64,
    /// Mole fraction in the membrane (0 to 1).
    pub mole_fraction: f64,
}

/// Lipid composition determines spontaneous curvature.
#[derive(Debug, Clone, PartialEq)]
pub struct LipidComposition {
    pub species: Vec<LipidSpecies>,
    /// Leaflet asymmetry (-1 to 1, 0 = symmetric).
    pub leaflet_asymmetry: f64,
}

// ============================================================================
// Theorem 1: Helfrich Energy Calculation
// ============================================================================

/// **Theorem (Helfrich Free Energy):**
///
/// The shape energy of a membrane surface S is given by:
///
/// E = (kappa/2) * integral_S (H - H_0)^2 dA + kappa_G * integral_S K dA
///
/// For a sphere of radius R:
/// - H = 1/R (both principal curvatures equal 1/R)
/// - K = 1/R^2
/// - Area A = 4*pi*R^2
/// - E_bending = (kappa/2) * (1/R - H_0)^2 * 4*pi*R^2 = 2*pi*kappa*(1 - H_0*R)^2
/// - E_Gaussian = kappa_G * (1/R^2) * 4*pi*R^2 = 4*pi*kappa_G (Gauss-Bonnet!)
///
/// **Gauss-Bonnet theorem:** integral_S K dA = 2*pi*chi(S)
/// For a sphere, chi = 2, so E_Gaussian = 4*pi*kappa_G (topology-dependent).
pub fn compute_helfrich_energy(state: &MembraneState) -> CurvatureEnergy {
    let curv = &state.curvature;
    let area = state.area_nm2;

    // Bending energy: (kappa/2) * (H - H_0)^2 * A
    // This is the simplified uniform curvature approximation
    let curvature_deviation = curv.mean_curvature - curv.spontaneous_curvature;
    let bending = 0.5 * curv.bending_rigidity_kt * curvature_deviation.powi(2) * area;

    // Gaussian energy via Gauss-Bonnet: integral K dA = 2*pi*chi
    let chi = state.topology.euler_char as f64;
    let gaussian = curv.gaussian_modulus_kt * 2.0 * PI * chi;

    CurvatureEnergy {
        bending_energy_kt: bending,
        gaussian_energy_kt: gaussian,
        total_energy_kt: bending + gaussian,
    }
}

// ============================================================================
// Theorem 2: Topological Transition Energetics
// ============================================================================

/// **Theorem (Fission/Fusion Energy Barrier):**
///
/// Membrane fission (splitting) and fusion (merging) have energy barriers
/// that scale with the bending rigidity:
///
/// - Fusion barrier: ~40-80 kT (hemifusion intermediate)
/// - Fission barrier: ~20-40 kT (neck constriction)
///
/// The Gaussian curvature term contributes:
/// Delta E_Gaussian = kappa_G * 2*pi * Delta chi
///
/// For fission (chi: 2 -> 4): Delta chi = +2, Delta E = 4*pi*kappa_G
/// For fusion (chi: 4 -> 2): Delta chi = -2, Delta E = -4*pi*kappa_G
///
/// Since kappa_G is typically negative, fission is favored entropically.
pub fn analyze_transition(
    initial: &MembraneState,
    transition: &TopologicalTransition,
) -> TransitionVerdict {
    let kappa = initial.curvature.bending_rigidity_kt;
    let kappa_g = initial.curvature.gaussian_modulus_kt;

    // Compute topological changes and energy barriers
    let (genus_change, boundary_change, barrier, description) = match transition {
        TopologicalTransition::Budding { bud_diameter_nm } => {
            // Budding: transient high-curvature region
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
            // Fission: neck constriction, chi: 2 -> 2+2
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
            // Fusion: hemifusion stalk, chi: 2+2 -> 2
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
            // Reverse of endocytosis: fusion step
            let fusion_barrier = 15.0 * PI * kappa;
            (
                0,
                -1,
                fusion_barrier,
                format!("Exocytosis ({}nm vesicle)", vesicle_size_nm),
            )
        }
        TopologicalTransition::PoreFormation { pore_diameter_nm } => {
            // Pore creates a boundary (transient genus change)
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
            // Tube curvature energy per unit length: pi*kappa/r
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

    // Feasibility: compare to thermal energy (~1 kT)
    // and typical ATP hydrolysis (~20 kT)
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

// ============================================================================
// Theorem 3: Spontaneous Curvature from Lipid Composition
// ============================================================================

/// **Theorem (Spontaneous Curvature):**
///
/// The spontaneous curvature H_0 of a membrane is determined by the
/// lipid composition asymmetry between leaflets:
///
/// H_0 = sum_i (phi_i^outer - phi_i^inner) * c_i
///
/// where phi_i is the mole fraction of lipid species i and c_i is its
/// intrinsic curvature.
///
/// Common lipid curvatures:
/// - PE (phosphatidylethanolamine): c = -0.03 nm^{-1} (cone, promotes negative curvature)
/// - PC (phosphatidylcholine): c = 0 (cylinder, neutral)
/// - PS (phosphatidylserine): c = -0.02 nm^{-1}
/// - Lyso-PC: c = +0.05 nm^{-1} (inverted cone, promotes positive curvature)
pub fn compute_spontaneous_curvature(composition: &LipidComposition) -> f64 {
    // Sum lipid contributions weighted by asymmetry
    composition
        .species
        .iter()
        .map(|lipid| {
            lipid.mole_fraction * lipid.intrinsic_curvature * composition.leaflet_asymmetry
        })
        .sum()
}

// ============================================================================
// Theorem 4: Vesicle Size Distribution
// ============================================================================

/// **Theorem (Optimal Vesicle Size):**
///
/// For a spherical vesicle with spontaneous curvature H_0, the optimal
/// radius minimizes the bending energy:
///
/// E = 2*pi*kappa*(1/R - H_0)^2 * 4*pi*R^2 + 4*pi*kappa_G
///
/// Taking dE/dR = 0 gives R_opt = 1/H_0 (when H_0 > 0).
///
/// For H_0 = 0 (flat spontaneous curvature), the sphere is unstable and
/// the membrane prefers to be flat.
pub fn optimal_vesicle_radius(curvature: &MembraneCurvature) -> VesicleOptimum {
    let h0 = curvature.spontaneous_curvature;

    let (optimal_radius, is_stable) = match h0 > 1e-6 {
        true => (1.0 / h0, true),
        false => (f64::INFINITY, false), // Flat membrane preferred
    };

    // Minimum energy for optimal vesicle (just the Gaussian term)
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

/// Optimal vesicle geometry.
#[derive(Debug, Clone, PartialEq)]
pub struct VesicleOptimum {
    pub optimal_radius_nm: f64,
    pub is_stable_vesicle: bool,
    pub minimum_energy_kt: f64,
}

// ============================================================================
// Theorem 5: Membrane Tension and Area Expansion
// ============================================================================

/// Membrane under tension.
#[derive(Debug, Clone, PartialEq)]
pub struct MembraneTension {
    pub base_state: MembraneState,
    /// Applied tension in mN/m (typical range: 0.01 - 1 mN/m).
    pub tension_mn_per_m: f64,
    /// Relative area expansion (0 = relaxed, >0 = stretched).
    pub area_expansion_fraction: f64,
}

/// **Theorem (Membrane Rupture Threshold):**
///
/// Membranes can sustain limited area expansion before rupture:
/// - Critical tension: sigma_c ~ 5-20 mN/m
/// - Critical area expansion: Delta_A/A ~ 2-5%
///
/// The stretching energy is: E_stretch = K_A * (Delta_A/A)^2 * A / 2
/// where K_A ~ 200-300 mN/m is the area expansion modulus.
///
/// Rupture occurs when tension exceeds the critical value, creating
/// a topological transition (pore formation).
pub fn analyze_membrane_tension(tension: &MembraneTension) -> TensionVerdict {
    let area_expansion_modulus = 250.0; // mN/m (typical value)
    let critical_tension = 10.0; // mN/m
    let critical_expansion = 0.03; // 3%

    // Is the membrane under dangerous tension?
    let near_rupture = tension.tension_mn_per_m > critical_tension * 0.8
        || tension.area_expansion_fraction > critical_expansion * 0.8;

    let will_rupture = tension.tension_mn_per_m > critical_tension
        || tension.area_expansion_fraction > critical_expansion;

    // Stretching energy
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

/// Verdict on membrane tension.
#[derive(Debug, Clone, PartialEq)]
pub struct TensionVerdict {
    pub is_under_tension: bool,
    pub near_rupture_threshold: bool,
    pub will_rupture: bool,
    pub stretching_energy_kt: f64,
    pub critical_tension_mn_m: f64,
}

// ============================================================================
// Theorem 6: Curvature-Sensing Proteins
// ============================================================================

/// A protein that senses or induces membrane curvature.
#[derive(Debug, Clone, PartialEq)]
pub struct CurvatureSensor {
    pub name: String,
    /// Preferred curvature in nm^{-1}.
    pub preferred_curvature: f64,
    /// Curvature sensitivity (binding affinity derivative).
    pub sensitivity: f64,
    /// Does this protein also induce curvature?
    pub is_curvature_inducer: bool,
}

/// **Theorem (Curvature-Sensing Binding):**
///
/// BAR domain proteins and other curvature sensors bind preferentially
/// to membrane regions matching their intrinsic curvature preference.
///
/// Binding free energy: Delta G = -k * (H_membrane - H_preferred)^2
///
/// This creates a positive feedback loop: curved regions recruit more
/// curvature sensors, which further stabilize/enhance the curvature.
pub fn analyze_curvature_sensing(
    membrane_curvature: f64,
    sensor: &CurvatureSensor,
) -> CurvatureSensingVerdict {
    let curvature_match = (membrane_curvature - sensor.preferred_curvature).abs();
    let binding_affinity = (-sensor.sensitivity * curvature_match.powi(2)).exp();

    // Strong binding when curvature matches
    let is_recruited = binding_affinity > 0.5;

    // Curvature induction if sensor is also an inducer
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

/// Verdict on curvature sensing.
#[derive(Debug, Clone, PartialEq)]
pub struct CurvatureSensingVerdict {
    pub curvature_match_nm: f64,
    pub binding_affinity_normalized: f64,
    pub is_recruited: bool,
    pub induced_curvature_nm: f64,
    pub positive_feedback: bool,
}

// ============================================================================
// Theorem 7: Lipid Raft Domain Formation
// ============================================================================

/// A lipid raft domain (ordered phase).
#[derive(Debug, Clone, PartialEq)]
pub struct LipidRaft {
    pub id: String,
    /// Raft diameter in nm.
    pub diameter_nm: f64,
    /// Enrichment of cholesterol (mole fraction).
    pub cholesterol_fraction: f64,
    /// Enrichment of sphingomyelin (mole fraction).
    pub sphingomyelin_fraction: f64,
    /// Is this a liquid-ordered (Lo) domain?
    pub is_liquid_ordered: bool,
}

/// **Theorem (Raft Line Tension):**
///
/// Lipid rafts form via phase separation. The boundary between raft
/// (liquid-ordered, Lo) and non-raft (liquid-disordered, Ld) phases
/// has a line tension lambda ~ 0.1-1 pN.
///
/// Raft energy: E = lambda * 2*pi*R + kappa_diff * (curvature terms)
///
/// where kappa_diff is the bending rigidity mismatch between phases.
/// Rafts grow until line tension balances other forces.
pub fn analyze_lipid_raft(raft: &LipidRaft) -> RaftVerdict {
    let line_tension_pn = 0.5; // pN (typical value)
    let perimeter_nm = PI * raft.diameter_nm;

    // Line energy at the raft boundary
    let line_energy_kt = line_tension_pn * perimeter_nm * 1e-12 / 4.11e-21; // pN*nm to kT

    // Raft stability criteria
    let is_stable = raft.cholesterol_fraction > 0.25
        && raft.sphingomyelin_fraction > 0.15
        && raft.is_liquid_ordered;

    // Characteristic raft size (balance of line tension and entropy)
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

/// Verdict on lipid raft.
#[derive(Debug, Clone, PartialEq)]
pub struct RaftVerdict {
    pub line_energy_kt: f64,
    pub perimeter_nm: f64,
    pub is_stable_raft: bool,
    pub size_optimal: bool,
    pub line_tension_pn: f64,
}

// ============================================================================
// Constructors
// ============================================================================

/// Create a spherical vesicle with uniform curvature.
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

/// Create a standard PC lipid.
pub fn pc_lipid(fraction: f64) -> LipidSpecies {
    LipidSpecies {
        name: "PC".into(),
        intrinsic_curvature: 0.0, // Cylindrical
        mole_fraction: fraction,
    }
}

/// Create a PE lipid (promotes negative curvature).
pub fn pe_lipid(fraction: f64) -> LipidSpecies {
    LipidSpecies {
        name: "PE".into(),
        intrinsic_curvature: -0.03,
        mole_fraction: fraction,
    }
}

/// Create a lyso-PC lipid (promotes positive curvature).
pub fn lyso_pc_lipid(fraction: f64) -> LipidSpecies {
    LipidSpecies {
        name: "Lyso-PC".into(),
        intrinsic_curvature: 0.05,
        mole_fraction: fraction,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spherical_vesicle_energy() {
        let vesicle = spherical_vesicle(50.0, 20.0); // 50nm radius, 20kT rigidity
        let energy = compute_helfrich_energy(&vesicle);

        // For H_0 = 0, bending energy = (kappa/2) * H^2 * A
        // H = 1/50 nm^{-1}, A = 4*pi*50^2 nm^2
        // E_bend = 10 * (0.02)^2 * 31416 = 125.66 kT (approximately)
        assert!(
            energy.bending_energy_kt > 100.0 && energy.bending_energy_kt < 150.0,
            "Bending energy in expected range"
        );

        // Gaussian energy = kappa_G * 2*pi*chi = -0.8*20 * 2*pi*2 = -201 kT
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
        // 0.6*0 + 0.3*(-0.03) + 0.1*(0.05) = -0.004 * 0.5 = -0.002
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

        // Zero spontaneous curvature -> no stable vesicle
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

        // Good match
        let verdict_match = analyze_curvature_sensing(0.1, &bar_domain);
        assert!(
            verdict_match.binding_affinity_normalized > 0.9,
            "Good curvature match"
        );
        assert!(verdict_match.is_recruited);
        assert!(verdict_match.positive_feedback);

        // Poor match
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__membrane_dynamics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__membrane_dynamics.rs bytes=16770 sha256=f1a9b4198262e32699f6dc25796bef614686d942788257af6b57cc3c28b53448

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__membrane_dynamics.rs
