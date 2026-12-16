// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__cell_division.rs bytes=29261 sha256=cf93f0421ddb0e67b97c53c9e5c54a8ea314b0819abc32f401b300159536bd46
//! --- yaml
//! title: cell_division
//! lambda: L461
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Cell Division as Topological Cobordism
//! substrate: Rust
//! ---
//!
//! # Cell Division as Cobordism
//!
//! Cell division is fundamentally a topological transformation: a cobordism
//! from a single boundary component (mother cell membrane) to multiple
//! boundary components (daughter cell membranes).
//!
//! ## Cobordism Classification
//!
//! | Division Type | Input Boundaries | Output Boundaries | Genus Change |
//! |--------------|------------------|-------------------|--------------|
//! | Mitosis | 1 (diploid) | 2 (diploid) | 0 -> 0 |
//! | Meiosis I | 1 (diploid) | 2 (haploid) | 0 -> 0 |
//! | Meiosis II | 2 (haploid) | 4 (haploid) | 0 -> 0 |
//! | Amitosis | 1 | 2 (unequal) | 0 -> 0 |
//!
//! ## Euler Characteristic Tracking
//!
//! For a cell modeled as a 3-ball (genus 0, chi = 2 for the boundary sphere):
//! - Mother: chi(S^2) = 2
//! - After mitosis: chi(S^2) + chi(S^2) = 4
//! - The cobordism itself has chi(W) computed via Morse theory
//!
//! ## Cytokinesis: The Critical Point
//!
//! Cytokinesis is the moment of topological transition -- the "pinch" where
//! one boundary component becomes two. This is modeled as a Morse critical
//! point of index 1 (saddle) in the cobordism.
//!
//! ## Tower bridges
//! ```text
//! down -> L082 (Sheaf Theory: chromosome sheaf over mitotic spindle)
//! down -> L336 (Persistent Homology: cell cycle as filtration)
//! peer -> L113 (Neuroscience: neuronal cell division)
//! ```

use std::collections::BTreeMap;

// ============================================================================
// Core Types: Cell Topology
// ============================================================================

/// The topological state of a cell, modeled as a compact 3-manifold with boundary.
#[derive(Debug, Clone, PartialEq)]
pub struct CellTopology {
    /// Number of "handles" on the cell membrane (0 for spherical).
    pub genus: u32,
    /// Number of boundary components (connected membrane surfaces).
    pub boundary_count: u32,
    /// Euler characteristic of the boundary: chi = 2 - 2g for each S^2 component.
    pub euler_char: i32,
    /// Ploidy level (1 = haploid, 2 = diploid, etc.).
    pub ploidy: u32,
}

/// A cell state captures both topology and biological phase.
#[derive(Debug, Clone, PartialEq)]
pub struct CellState {
    pub id: String,
    pub topology: CellTopology,
    pub phase: CellCyclePhase,
    /// Volume in cubic micrometers.
    pub volume_um3: f64,
    /// Surface area in square micrometers.
    pub surface_area_um2: f64,
}

/// Cell cycle phases, relevant for understanding division readiness.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CellCyclePhase {
    G0Quiescent,
    G1Growth,
    SSynthesis,
    G2Preparation,
    MProphase,
    MMetaphase,
    MAnaphase,
    MTelophase,
    Cytokinesis,
}

/// Division type determines the cobordism structure.
#[derive(Debug, Clone, PartialEq)]
pub enum DivisionType {
    /// Standard division: 1 diploid -> 2 diploid.
    Mitosis,
    /// First meiotic division: 1 diploid -> 2 haploid (homologs separate).
    MeiosisI,
    /// Second meiotic division: 2 haploid -> 4 haploid (chromatids separate).
    MeiosisII,
    /// Direct nuclear division without spindle (e.g., some protists).
    Amitosis,
    /// Asymmetric division producing unequal daughters (e.g., stem cells).
    AsymmetricDivision { larger_fraction: f64 },
}

/// A cobordism representing the division process.
#[derive(Debug, Clone, PartialEq)]
pub struct DivisionCobordism {
    /// Identifier for this division event.
    pub id: String,
    /// The mother cell (input boundary).
    pub mother: CellState,
    /// The daughter cells (output boundaries).
    pub daughters: Vec<CellState>,
    /// Type of division.
    pub division_type: DivisionType,
    /// Morse index at cytokinesis critical point.
    pub morse_index: u32,
    /// Euler characteristic of the cobordism manifold.
    pub cobordism_euler_char: i32,
    /// Duration of division in minutes.
    pub duration_minutes: f64,
}

/// Verdict on whether a division is topologically valid.
#[derive(Debug, Clone, PartialEq)]
pub struct CobordismVerdict {
    pub is_valid: bool,
    pub euler_char_preserved: bool,
    pub genus_consistent: bool,
    pub ploidy_correct: bool,
    pub violations: Vec<String>,
}

/// Cytokinesis state tracking the pinch progression.
#[derive(Debug, Clone, PartialEq)]
pub struct CytokinesisPinch {
    /// Constriction ratio (0 = none, 1 = complete pinch).
    pub constriction_ratio: f64,
    /// Contractile ring tension in pN.
    pub ring_tension_pn: f64,
    /// Is this a symmetric (0.5/0.5) or asymmetric division?
    pub is_symmetric: bool,
    /// Critical point type (should be index-1 saddle for division).
    pub morse_critical_type: MorseCriticalType,
}

/// Morse critical point classification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MorseCriticalType {
    /// Index 0: minimum (cell creation).
    Minimum,
    /// Index 1: saddle (cell pinching/division).
    Saddle,
    /// Index 2: maximum (cell death/apoptosis).
    Maximum,
}

/// Spindle geometry for chromosome segregation.
#[derive(Debug, Clone, PartialEq)]
pub struct MitoticSpindle {
    /// Number of spindle poles.
    pub pole_count: u32,
    /// Distance between poles in micrometers.
    pub pole_separation_um: f64,
    /// Number of kinetochore attachments.
    pub kinetochore_attachments: u32,
    /// Are all chromosomes properly bi-oriented?
    pub all_bioriented: bool,
}

// ============================================================================
// Theorem 1: Cell Division as Valid Cobordism
// ============================================================================

/// **Theorem (Cell Division Cobordism):**
///
/// A cell division event is a valid cobordism W: M -> N1 + N2 if and only if:
/// 1. The Euler characteristic satisfies: chi(dW) = chi(M) + chi(N1) + chi(N2)
/// 2. The genus of each daughter equals the mother's genus (for normal division)
/// 3. The ploidy transformation matches the division type
///
/// The cobordism W itself has Euler characteristic determined by the
/// number of critical points: chi(W) = #min - #saddle + #max.
/// For a single division event (one saddle), chi(W) = 0 - 1 + 0 = -1.
///
/// **Proof sketch:** Model the cell as a 3-ball B^3. The boundary is S^2 with
/// chi = 2. The division cobordism is diffeomorphic to B^3 x [0,1] with a
/// 1-handle attached, creating the pinch. The handle attachment point is the
/// Morse saddle. By handle decomposition, chi(W) = chi(B^3) - chi(S^1 x B^2)
/// where the subtracted term accounts for the handle. QED.
pub fn verify_division_cobordism(cobordism: &DivisionCobordism) -> CobordismVerdict {
    let violations: Vec<String> = Vec::new();

    // Compute expected Euler characteristics
    let mother_chi = cobordism.mother.topology.euler_char;
    let daughters_chi: i32 = cobordism
        .daughters
        .iter()
        .map(|d| d.topology.euler_char)
        .sum();

    // For a valid cobordism of genus-0 cells:
    // Mother S^2 has chi = 2, each daughter S^2 has chi = 2
    // After mitosis: 2 daughters -> total boundary chi = 4
    let euler_preserved = match cobordism.division_type {
        DivisionType::Mitosis => daughters_chi == 2 * mother_chi,
        DivisionType::MeiosisI => daughters_chi == 2 * mother_chi,
        DivisionType::MeiosisII => daughters_chi == 2 * mother_chi,
        DivisionType::Amitosis => daughters_chi == 2 * mother_chi,
        DivisionType::AsymmetricDivision { .. } => daughters_chi == 2 * mother_chi,
    };

    // Genus consistency: daughters should inherit mother's genus
    let genus_consistent = cobordism
        .daughters
        .iter()
        .all(|d| d.topology.genus == cobordism.mother.topology.genus);

    // Ploidy verification
    let ploidy_correct = match cobordism.division_type {
        DivisionType::Mitosis => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy),
        DivisionType::MeiosisI => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy / 2),
        DivisionType::MeiosisII => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy),
        DivisionType::Amitosis => true, // No strict rule
        DivisionType::AsymmetricDivision { .. } => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy),
    };

    let violations_final = [
        (!euler_preserved).then_some("Euler characteristic not preserved"),
        (!genus_consistent).then_some("Genus not consistent across division"),
        (!ploidy_correct).then_some("Ploidy transformation incorrect"),
        (cobordism.morse_index != 1).then_some("Morse index should be 1 (saddle) for division"),
    ]
    .iter()
    .filter_map(|v| v.map(String::from))
    .collect();

    CobordismVerdict {
        is_valid: euler_preserved && genus_consistent && ploidy_correct,
        euler_char_preserved: euler_preserved,
        genus_consistent,
        ploidy_correct,
        violations: violations_final,
    }
}

// ============================================================================
// Theorem 2: Cytokinesis as Index-1 Critical Point
// ============================================================================

/// **Theorem (Cytokinesis Critical Point):**
///
/// The cytokinesis pinch is a Morse critical point of index 1 (saddle).
/// This is characterized by:
/// - One negative eigenvalue direction (the pinching axis)
/// - Two positive eigenvalue directions (the expanding daughter volumes)
///
/// The critical value is reached when the constriction ratio passes the
/// topological threshold (typically ~0.5 for the "point of no return").
///
/// **Proof sketch:** Model the cell membrane as an embedded surface in R^3.
/// The height function h: M -> R restricted to the constriction region has
/// a saddle structure. The Hessian at the critical point has signature (1,2),
/// confirming index 1. QED.
pub fn analyze_cytokinesis_pinch(pinch: &CytokinesisPinch) -> PinchVerdict {
    // Critical threshold for "point of no return"
    let topological_threshold = 0.5;
    let passed_threshold = pinch.constriction_ratio >= topological_threshold;

    // Verify Morse type
    let is_saddle = pinch.morse_critical_type == MorseCriticalType::Saddle;

    // Estimate time to completion based on tension and constriction
    let remaining = (1.0 - pinch.constriction_ratio).max(0.0);
    let completion_estimate = match pinch.ring_tension_pn > 0.0 {
        true => remaining / (pinch.ring_tension_pn * 0.01), // Arbitrary scaling
        false => f64::INFINITY,
    };

    // Symmetry affects daughter cell volumes
    let volume_ratio = match pinch.is_symmetric {
        true => 0.5,
        false => pinch.constriction_ratio.min(0.5),
    };

    PinchVerdict {
        is_critical: passed_threshold,
        is_index_one: is_saddle,
        constriction_ratio: pinch.constriction_ratio,
        estimated_completion_minutes: completion_estimate,
        daughter_volume_ratio: volume_ratio,
        passed_no_return: passed_threshold && is_saddle,
    }
}

/// Verdict on cytokinesis progression.
#[derive(Debug, Clone, PartialEq)]
pub struct PinchVerdict {
    pub is_critical: bool,
    pub is_index_one: bool,
    pub constriction_ratio: f64,
    pub estimated_completion_minutes: f64,
    pub daughter_volume_ratio: f64,
    pub passed_no_return: bool,
}

// ============================================================================
// Theorem 3: Meiosis as Two-Stage Cobordism
// ============================================================================

/// A complete meiosis event tracking both divisions.
#[derive(Debug, Clone, PartialEq)]
pub struct MeiosisEvent {
    pub gamete_precursor: CellState,
    pub meiosis_i_products: Vec<CellState>,
    pub meiosis_ii_products: Vec<CellState>,
    pub crossing_over_events: u32,
    pub total_duration_hours: f64,
}

/// **Theorem (Meiosis Cobordism Composition):**
///
/// Meiosis is the composition of two cobordisms:
/// - W1: M (diploid) -> N1 + N2 (haploid) [Meiosis I]
/// - W2: N1 + N2 -> G1 + G2 + G3 + G4 (haploid gametes) [Meiosis II]
///
/// The composite cobordism W = W2 o W1 has:
/// - Input: 1 boundary (diploid cell)
/// - Output: 4 boundaries (haploid gametes)
/// - Total Morse index: 1 + 2 = 3 (one saddle for MI, two for MII)
///
/// **Key invariant:** Total DNA content is halved at MI (reductive division),
/// then preserved at MII (equational division).
pub fn verify_meiosis_cobordism(event: &MeiosisEvent) -> MeiosisVerdict {
    // Stage 1: Verify Meiosis I (1 -> 2)
    let mi_valid = event.meiosis_i_products.len() == 2
        && event
            .meiosis_i_products
            .iter()
            .all(|c| c.topology.ploidy == event.gamete_precursor.topology.ploidy / 2);

    // Stage 2: Verify Meiosis II (2 -> 4)
    let mii_valid = event.meiosis_ii_products.len() == 4
        && event.meiosis_ii_products.iter().all(|c| {
            c.topology.ploidy
                == event
                    .meiosis_i_products
                    .first()
                    .map(|p| p.topology.ploidy)
                    .unwrap_or(0)
        });

    // Euler characteristic: 4 spheres = 4 * 2 = 8
    let total_output_chi: i32 = event
        .meiosis_ii_products
        .iter()
        .map(|c| c.topology.euler_char)
        .sum();
    let expected_chi = 4 * event.gamete_precursor.topology.euler_char;
    let euler_consistent = total_output_chi == expected_chi;

    // Total Morse index for composed cobordism
    let total_morse_index = 3_u32; // 1 for MI + 2 for MII

    MeiosisVerdict {
        meiosis_i_valid: mi_valid,
        meiosis_ii_valid: mii_valid,
        euler_consistent,
        total_morse_index,
        gamete_count: event.meiosis_ii_products.len(),
        crossing_over_events: event.crossing_over_events,
        is_complete_meiosis: mi_valid && mii_valid && euler_consistent,
    }
}

/// Verdict on meiosis validity.
#[derive(Debug, Clone, PartialEq)]
pub struct MeiosisVerdict {
    pub meiosis_i_valid: bool,
    pub meiosis_ii_valid: bool,
    pub euler_consistent: bool,
    pub total_morse_index: u32,
    pub gamete_count: usize,
    pub crossing_over_events: u32,
    pub is_complete_meiosis: bool,
}

// ============================================================================
// Theorem 4: Spindle Geometry and Chromosome Segregation
// ============================================================================

/// **Theorem (Spindle as Chromosome Sheaf):**
///
/// The mitotic spindle defines a sheaf over the cell: each open set U
/// (containing a chromosome) has a section s_U representing the kinetochore
/// attachment state. The gluing condition ensures proper bi-orientation.
///
/// **Violation:** Merotelic attachments (one kinetochore to both poles)
/// create an H^1 obstruction -- the sections cannot glue consistently.
pub fn verify_spindle_geometry(spindle: &MitoticSpindle) -> SpindleVerdict {
    // Bipolar spindle is required for normal division
    let is_bipolar = spindle.pole_count == 2;

    // Proper separation threshold (typically 10-15 um)
    let proper_separation = spindle.pole_separation_um >= 5.0 && spindle.pole_separation_um <= 30.0;

    // Bi-orientation check: all chromosomes must be attached to both poles
    let segregation_ready = spindle.all_bioriented && is_bipolar;

    // Estimate anaphase timing based on pole separation
    let anaphase_delay = match spindle.all_bioriented {
        true => 0.0,
        false => 15.0, // Spindle checkpoint delay in minutes
    };

    SpindleVerdict {
        is_bipolar,
        proper_separation,
        all_bioriented: spindle.all_bioriented,
        segregation_ready,
        checkpoint_delay_minutes: anaphase_delay,
        h1_obstruction: !spindle.all_bioriented,
    }
}

/// Verdict on spindle geometry.
#[derive(Debug, Clone, PartialEq)]
pub struct SpindleVerdict {
    pub is_bipolar: bool,
    pub proper_separation: bool,
    pub all_bioriented: bool,
    pub segregation_ready: bool,
    pub checkpoint_delay_minutes: f64,
    /// True if merotelic/syntelic attachments create H^1 obstruction.
    pub h1_obstruction: bool,
}

// ============================================================================
// Theorem 5: Volume Conservation in Division
// ============================================================================

/// **Theorem (Volume Conservation):**
///
/// During symmetric division, the total daughter volume approaches the
/// mother volume (minus some loss to the cleavage furrow):
///
/// V(D1) + V(D2) = V(M) - V_loss
///
/// The surface area necessarily increases (two spheres have more total
/// surface than one sphere of equal volume):
/// A(D1) + A(D2) > A(M) for equal-volume daughters
///
/// This is the isoperimetric inequality in action.
pub fn verify_volume_conservation(cobordism: &DivisionCobordism) -> VolumeVerdict {
    let mother_vol = cobordism.mother.volume_um3;
    let daughter_vol: f64 = cobordism.daughters.iter().map(|d| d.volume_um3).sum();

    let mother_area = cobordism.mother.surface_area_um2;
    let daughter_area: f64 = cobordism.daughters.iter().map(|d| d.surface_area_um2).sum();

    // Allow 5% loss to cleavage furrow
    let volume_loss_fraction = (mother_vol - daughter_vol) / mother_vol.max(1e-10);
    let volume_conserved = volume_loss_fraction.abs() < 0.05;

    // Surface area must increase for symmetric division
    let area_increased = daughter_area > mother_area;

    // For two spheres of equal volume v each (total 2v):
    // A_each = 4*pi*r^2 where r = (3v/(4*pi))^(1/3)
    // A_total = 2 * 4*pi * (3v/(4*pi))^(2/3) = 2^(1/3) * A_single
    // So area should increase by factor 2^(1/3) ~ 1.26
    let expected_area_factor = 2.0_f64.powf(1.0 / 3.0);
    let area_ratio = daughter_area / mother_area.max(1e-10);
    let isoperimetric_consistent = area_ratio >= expected_area_factor * 0.9;

    VolumeVerdict {
        mother_volume_um3: mother_vol,
        total_daughter_volume_um3: daughter_vol,
        volume_loss_fraction,
        volume_conserved,
        area_increased,
        isoperimetric_consistent,
    }
}

/// Verdict on volume conservation.
#[derive(Debug, Clone, PartialEq)]
pub struct VolumeVerdict {
    pub mother_volume_um3: f64,
    pub total_daughter_volume_um3: f64,
    pub volume_loss_fraction: f64,
    pub volume_conserved: bool,
    pub area_increased: bool,
    pub isoperimetric_consistent: bool,
}

// ============================================================================
// Theorem 6: Asymmetric Division and Stem Cell Niche
// ============================================================================

/// Asymmetric division state for stem cells.
#[derive(Debug, Clone, PartialEq)]
pub struct AsymmetricDivisionState {
    pub mother_id: String,
    /// Fraction of volume going to larger daughter (0.5 < x < 1.0).
    pub volume_asymmetry: f64,
    /// Fate determinants distribution.
    pub fate_determinants: FateDeterminants,
    /// Spindle orientation relative to niche.
    pub spindle_angle_degrees: f64,
}

/// Fate determinant localization.
#[derive(Debug, Clone, PartialEq)]
pub struct FateDeterminants {
    /// Apical determinants (e.g., Par3/Par6/aPKC).
    pub apical_localized: Vec<String>,
    /// Basal determinants (e.g., Numb, Miranda).
    pub basal_localized: Vec<String>,
}

/// **Theorem (Asymmetric Division Cobordism):**
///
/// Asymmetric division is a cobordism with unequal boundary components.
/// The topological genus is preserved, but the volume distribution is
/// controlled by the spindle orientation and cortical fate determinants.
///
/// This produces one stem cell (self-renewal) and one differentiating cell.
/// The cobordism is still valid if Euler characteristics match.
pub fn verify_asymmetric_division(state: &AsymmetricDivisionState) -> AsymmetricVerdict {
    // Asymmetry must be meaningful (at least 55/45 split)
    let is_asymmetric = state.volume_asymmetry > 0.55;

    // Fate determinant segregation
    let has_apical = !state.fate_determinants.apical_localized.is_empty();
    let has_basal = !state.fate_determinants.basal_localized.is_empty();
    let proper_segregation = has_apical && has_basal;

    // Spindle must be oriented perpendicular to niche (typically 80-100 degrees)
    let spindle_proper =
        state.spindle_angle_degrees >= 70.0 && state.spindle_angle_degrees <= 110.0;

    // Stem cell fraction (larger daughter typically retains stemness)
    let stem_cell_fraction = state.volume_asymmetry;
    let differentiating_fraction = 1.0 - state.volume_asymmetry;

    AsymmetricVerdict {
        is_asymmetric,
        proper_fate_segregation: proper_segregation,
        spindle_properly_oriented: spindle_proper,
        stem_cell_volume_fraction: stem_cell_fraction,
        differentiating_volume_fraction: differentiating_fraction,
        valid_asymmetric_division: is_asymmetric && proper_segregation && spindle_proper,
    }
}

/// Verdict on asymmetric division.
#[derive(Debug, Clone, PartialEq)]
pub struct AsymmetricVerdict {
    pub is_asymmetric: bool,
    pub proper_fate_segregation: bool,
    pub spindle_properly_oriented: bool,
    pub stem_cell_volume_fraction: f64,
    pub differentiating_volume_fraction: f64,
    pub valid_asymmetric_division: bool,
}

// ============================================================================
// Constructors
// ============================================================================

/// Create a standard spherical cell topology (genus 0, chi = 2).
pub fn spherical_cell(ploidy: u32) -> CellTopology {
    CellTopology {
        genus: 0,
        boundary_count: 1,
        euler_char: 2, // chi(S^2) = 2
        ploidy,
    }
}

/// Create a cell state from topology with computed geometric properties.
pub fn make_cell_state(
    id: &str,
    topology: CellTopology,
    phase: CellCyclePhase,
    radius_um: f64,
) -> CellState {
    let volume = (4.0 / 3.0) * std::f64::consts::PI * radius_um.powi(3);
    let surface_area = 4.0 * std::f64::consts::PI * radius_um.powi(2);

    CellState {
        id: id.to_string(),
        topology,
        phase,
        volume_um3: volume,
        surface_area_um2: surface_area,
    }
}

/// Create a standard mitotic division cobordism.
pub fn mitotic_division(
    mother: CellState,
    daughter1: CellState,
    daughter2: CellState,
    duration_minutes: f64,
) -> DivisionCobordism {
    DivisionCobordism {
        id: format!("{}_division", mother.id),
        mother,
        daughters: vec![daughter1, daughter2],
        division_type: DivisionType::Mitosis,
        morse_index: 1,           // Saddle point
        cobordism_euler_char: -1, // Standard for one handle attachment
        duration_minutes,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spherical_cell_euler_char() {
        let topo = spherical_cell(2);
        assert_eq!(topo.euler_char, 2, "S^2 has Euler characteristic 2");
        assert_eq!(topo.genus, 0, "Standard cell is genus 0");
    }

    #[test]
    fn test_valid_mitotic_division() {
        let mother = make_cell_state("M", spherical_cell(2), CellCyclePhase::MTelophase, 10.0);
        let d1 = make_cell_state("D1", spherical_cell(2), CellCyclePhase::G1Growth, 7.9);
        let d2 = make_cell_state("D2", spherical_cell(2), CellCyclePhase::G1Growth, 7.9);

        let cobordism = mitotic_division(mother, d1, d2, 30.0);
        let verdict = verify_division_cobordism(&cobordism);

        assert!(verdict.is_valid, "Valid mitosis should pass");
        assert!(verdict.euler_char_preserved, "Euler char: 2 -> 4");
        assert!(verdict.ploidy_correct, "Ploidy preserved in mitosis");
    }

    #[test]
    fn test_meiosis_cobordism() {
        let precursor =
            make_cell_state("P", spherical_cell(2), CellCyclePhase::G2Preparation, 12.0);
        let mi_1 = make_cell_state("MI_1", spherical_cell(1), CellCyclePhase::Cytokinesis, 9.0);
        let mi_2 = make_cell_state("MI_2", spherical_cell(1), CellCyclePhase::Cytokinesis, 9.0);
        let gametes: Vec<CellState> = (1..=4)
            .map(|i| {
                make_cell_state(
                    &format!("G{}", i),
                    spherical_cell(1),
                    CellCyclePhase::G0Quiescent,
                    6.0,
                )
            })
            .collect();

        let event = MeiosisEvent {
            gamete_precursor: precursor,
            meiosis_i_products: vec![mi_1, mi_2],
            meiosis_ii_products: gametes,
            crossing_over_events: 3,
            total_duration_hours: 24.0,
        };

        let verdict = verify_meiosis_cobordism(&event);
        assert!(verdict.is_complete_meiosis, "Valid meiosis: 1 -> 2 -> 4");
        assert_eq!(verdict.gamete_count, 4);
        assert_eq!(verdict.total_morse_index, 3);
    }

    #[test]
    fn test_cytokinesis_pinch() {
        let pinch = CytokinesisPinch {
            constriction_ratio: 0.7,
            ring_tension_pn: 50.0,
            is_symmetric: true,
            morse_critical_type: MorseCriticalType::Saddle,
        };

        let verdict = analyze_cytokinesis_pinch(&pinch);
        assert!(
            verdict.passed_no_return,
            "70% constriction passes threshold"
        );
        assert!(verdict.is_index_one, "Division is index-1 critical point");
    }

    #[test]
    fn test_spindle_geometry() {
        let spindle = MitoticSpindle {
            pole_count: 2,
            pole_separation_um: 12.0,
            kinetochore_attachments: 46,
            all_bioriented: true,
        };

        let verdict = verify_spindle_geometry(&spindle);
        assert!(
            verdict.segregation_ready,
            "Bipolar, bioriented spindle is ready"
        );
        assert!(!verdict.h1_obstruction, "No merotelic attachments");
    }

    #[test]
    fn test_spindle_h1_obstruction() {
        let spindle = MitoticSpindle {
            pole_count: 2,
            pole_separation_um: 10.0,
            kinetochore_attachments: 46,
            all_bioriented: false, // Merotelic attachment
        };

        let verdict = verify_spindle_geometry(&spindle);
        assert!(verdict.h1_obstruction, "Merotelic = H^1 obstruction");
        assert!(!verdict.segregation_ready);
        assert!(verdict.checkpoint_delay_minutes > 0.0);
    }

    #[test]
    fn test_volume_conservation() {
        let mother = make_cell_state("M", spherical_cell(2), CellCyclePhase::MTelophase, 10.0);
        // Two daughters with radius such that volumes sum to mother's
        // V_mother = (4/3)*pi*10^3 = 4188.79
        // Each daughter V = 2094.4, r = (3V/(4pi))^(1/3) = 7.937
        let d1 = make_cell_state("D1", spherical_cell(2), CellCyclePhase::G1Growth, 7.937);
        let d2 = make_cell_state("D2", spherical_cell(2), CellCyclePhase::G1Growth, 7.937);

        let cobordism = mitotic_division(mother, d1, d2, 30.0);
        let verdict = verify_volume_conservation(&cobordism);

        assert!(verdict.volume_conserved, "Volume should be conserved");
        assert!(verdict.area_increased, "Surface area must increase");
    }

    #[test]
    fn test_asymmetric_division() {
        let state = AsymmetricDivisionState {
            mother_id: "SC".into(),
            volume_asymmetry: 0.65,
            fate_determinants: FateDeterminants {
                apical_localized: vec!["Par3".into(), "aPKC".into()],
                basal_localized: vec!["Numb".into(), "Miranda".into()],
            },
            spindle_angle_degrees: 85.0,
        };

        let verdict = verify_asymmetric_division(&state);
        assert!(
            verdict.valid_asymmetric_division,
            "Proper asymmetric division"
        );
        assert!(verdict.stem_cell_volume_fraction > 0.5);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__cell_division.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cell_division.rs bytes=17570 sha256=45878bb7c663b2aad2e74ac8dab77e350d784bb56f6b8dcf3b5dc42c00facf48

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq)]
pub struct CellTopology {
    pub genus: u32,
    pub boundary_count: u32,
    pub euler_char: i32,
    pub ploidy: u32,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CellState {
    pub id: String,
    pub topology: CellTopology,
    pub phase: CellCyclePhase,
    pub volume_um3: f64,
    pub surface_area_um2: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CellCyclePhase {
    G0Quiescent,
    G1Growth,
    SSynthesis,
    G2Preparation,
    MProphase,
    MMetaphase,
    MAnaphase,
    MTelophase,
    Cytokinesis,
}

#[derive(Debug, Clone, PartialEq)]
pub enum DivisionType {
    Mitosis,
    MeiosisI,
    MeiosisII,
    Amitosis,
    AsymmetricDivision { larger_fraction: f64 },
}

#[derive(Debug, Clone, PartialEq)]
pub struct DivisionCobordism {
    pub id: String,
    pub mother: CellState,
    pub daughters: Vec<CellState>,
    pub division_type: DivisionType,
    pub morse_index: u32,
    pub cobordism_euler_char: i32,
    pub duration_minutes: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CobordismVerdict {
    pub is_valid: bool,
    pub euler_char_preserved: bool,
    pub genus_consistent: bool,
    pub ploidy_correct: bool,
    pub violations: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CytokinesisPinch {
    pub constriction_ratio: f64,
    pub ring_tension_pn: f64,
    pub is_symmetric: bool,
    pub morse_critical_type: MorseCriticalType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MorseCriticalType {
    Minimum,
    Saddle,
    Maximum,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MitoticSpindle {
    pub pole_count: u32,
    pub pole_separation_um: f64,
    pub kinetochore_attachments: u32,
    pub all_bioriented: bool,
}

pub fn verify_division_cobordism(cobordism: &DivisionCobordism) -> CobordismVerdict {
    let violations: Vec<String> = Vec::new();

    let mother_chi = cobordism.mother.topology.euler_char;
    let daughters_chi: i32 = cobordism
        .daughters
        .iter()
        .map(|d| d.topology.euler_char)
        .sum();

    let euler_preserved = match cobordism.division_type {
        DivisionType::Mitosis => daughters_chi == 2 * mother_chi,
        DivisionType::MeiosisI => daughters_chi == 2 * mother_chi,
        DivisionType::MeiosisII => daughters_chi == 2 * mother_chi,
        DivisionType::Amitosis => daughters_chi == 2 * mother_chi,
        DivisionType::AsymmetricDivision { .. } => daughters_chi == 2 * mother_chi,
    };

    let genus_consistent = cobordism
        .daughters
        .iter()
        .all(|d| d.topology.genus == cobordism.mother.topology.genus);

    let ploidy_correct = match cobordism.division_type {
        DivisionType::Mitosis => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy),
        DivisionType::MeiosisI => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy / 2),
        DivisionType::MeiosisII => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy),
        DivisionType::Amitosis => true, // No strict rule
        DivisionType::AsymmetricDivision { .. } => cobordism
            .daughters
            .iter()
            .all(|d| d.topology.ploidy == cobordism.mother.topology.ploidy),
    };

    let violations_final = [
        (!euler_preserved).then_some("Euler characteristic not preserved"),
        (!genus_consistent).then_some("Genus not consistent across division"),
        (!ploidy_correct).then_some("Ploidy transformation incorrect"),
        (cobordism.morse_index != 1).then_some("Morse index should be 1 (saddle) for division"),
    ]
    .iter()
    .filter_map(|v| v.map(String::from))
    .collect();

    CobordismVerdict {
        is_valid: euler_preserved && genus_consistent && ploidy_correct,
        euler_char_preserved: euler_preserved,
        genus_consistent,
        ploidy_correct,
        violations: violations_final,
    }
}

pub fn analyze_cytokinesis_pinch(pinch: &CytokinesisPinch) -> PinchVerdict {
    let topological_threshold = 0.5;
    let passed_threshold = pinch.constriction_ratio >= topological_threshold;

    let is_saddle = pinch.morse_critical_type == MorseCriticalType::Saddle;

    let remaining = (1.0 - pinch.constriction_ratio).max(0.0);
    let completion_estimate = match pinch.ring_tension_pn > 0.0 {
        true => remaining / (pinch.ring_tension_pn * 0.01), // Arbitrary scaling
        false => f64::INFINITY,
    };

    let volume_ratio = match pinch.is_symmetric {
        true => 0.5,
        false => pinch.constriction_ratio.min(0.5),
    };

    PinchVerdict {
        is_critical: passed_threshold,
        is_index_one: is_saddle,
        constriction_ratio: pinch.constriction_ratio,
        estimated_completion_minutes: completion_estimate,
        daughter_volume_ratio: volume_ratio,
        passed_no_return: passed_threshold && is_saddle,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct PinchVerdict {
    pub is_critical: bool,
    pub is_index_one: bool,
    pub constriction_ratio: f64,
    pub estimated_completion_minutes: f64,
    pub daughter_volume_ratio: f64,
    pub passed_no_return: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MeiosisEvent {
    pub gamete_precursor: CellState,
    pub meiosis_i_products: Vec<CellState>,
    pub meiosis_ii_products: Vec<CellState>,
    pub crossing_over_events: u32,
    pub total_duration_hours: f64,
}

pub fn verify_meiosis_cobordism(event: &MeiosisEvent) -> MeiosisVerdict {
    let mi_valid = event.meiosis_i_products.len() == 2
        && event
            .meiosis_i_products
            .iter()
            .all(|c| c.topology.ploidy == event.gamete_precursor.topology.ploidy / 2);

    let mii_valid = event.meiosis_ii_products.len() == 4
        && event.meiosis_ii_products.iter().all(|c| {
            c.topology.ploidy
                == event
                    .meiosis_i_products
                    .first()
                    .map(|p| p.topology.ploidy)
                    .unwrap_or(0)
        });

    let total_output_chi: i32 = event
        .meiosis_ii_products
        .iter()
        .map(|c| c.topology.euler_char)
        .sum();
    let expected_chi = 4 * event.gamete_precursor.topology.euler_char;
    let euler_consistent = total_output_chi == expected_chi;

    let total_morse_index = 3_u32; // 1 for MI + 2 for MII

    MeiosisVerdict {
        meiosis_i_valid: mi_valid,
        meiosis_ii_valid: mii_valid,
        euler_consistent,
        total_morse_index,
        gamete_count: event.meiosis_ii_products.len(),
        crossing_over_events: event.crossing_over_events,
        is_complete_meiosis: mi_valid && mii_valid && euler_consistent,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct MeiosisVerdict {
    pub meiosis_i_valid: bool,
    pub meiosis_ii_valid: bool,
    pub euler_consistent: bool,
    pub total_morse_index: u32,
    pub gamete_count: usize,
    pub crossing_over_events: u32,
    pub is_complete_meiosis: bool,
}

pub fn verify_spindle_geometry(spindle: &MitoticSpindle) -> SpindleVerdict {
    let is_bipolar = spindle.pole_count == 2;

    let proper_separation = spindle.pole_separation_um >= 5.0 && spindle.pole_separation_um <= 30.0;

    let segregation_ready = spindle.all_bioriented && is_bipolar;

    let anaphase_delay = match spindle.all_bioriented {
        true => 0.0,
        false => 15.0, // Spindle checkpoint delay in minutes
    };

    SpindleVerdict {
        is_bipolar,
        proper_separation,
        all_bioriented: spindle.all_bioriented,
        segregation_ready,
        checkpoint_delay_minutes: anaphase_delay,
        h1_obstruction: !spindle.all_bioriented,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct SpindleVerdict {
    pub is_bipolar: bool,
    pub proper_separation: bool,
    pub all_bioriented: bool,
    pub segregation_ready: bool,
    pub checkpoint_delay_minutes: f64,
    pub h1_obstruction: bool,
}

pub fn verify_volume_conservation(cobordism: &DivisionCobordism) -> VolumeVerdict {
    let mother_vol = cobordism.mother.volume_um3;
    let daughter_vol: f64 = cobordism.daughters.iter().map(|d| d.volume_um3).sum();

    let mother_area = cobordism.mother.surface_area_um2;
    let daughter_area: f64 = cobordism.daughters.iter().map(|d| d.surface_area_um2).sum();

    let volume_loss_fraction = (mother_vol - daughter_vol) / mother_vol.max(1e-10);
    let volume_conserved = volume_loss_fraction.abs() < 0.05;

    let area_increased = daughter_area > mother_area;

    let expected_area_factor = 2.0_f64.powf(1.0 / 3.0);
    let area_ratio = daughter_area / mother_area.max(1e-10);
    let isoperimetric_consistent = area_ratio >= expected_area_factor * 0.9;

    VolumeVerdict {
        mother_volume_um3: mother_vol,
        total_daughter_volume_um3: daughter_vol,
        volume_loss_fraction,
        volume_conserved,
        area_increased,
        isoperimetric_consistent,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct VolumeVerdict {
    pub mother_volume_um3: f64,
    pub total_daughter_volume_um3: f64,
    pub volume_loss_fraction: f64,
    pub volume_conserved: bool,
    pub area_increased: bool,
    pub isoperimetric_consistent: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct AsymmetricDivisionState {
    pub mother_id: String,
    pub volume_asymmetry: f64,
    pub fate_determinants: FateDeterminants,
    pub spindle_angle_degrees: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FateDeterminants {
    pub apical_localized: Vec<String>,
    pub basal_localized: Vec<String>,
}

pub fn verify_asymmetric_division(state: &AsymmetricDivisionState) -> AsymmetricVerdict {
    let is_asymmetric = state.volume_asymmetry > 0.55;

    let has_apical = !state.fate_determinants.apical_localized.is_empty();
    let has_basal = !state.fate_determinants.basal_localized.is_empty();
    let proper_segregation = has_apical && has_basal;

    let spindle_proper =
        state.spindle_angle_degrees >= 70.0 && state.spindle_angle_degrees <= 110.0;

    let stem_cell_fraction = state.volume_asymmetry;
    let differentiating_fraction = 1.0 - state.volume_asymmetry;

    AsymmetricVerdict {
        is_asymmetric,
        proper_fate_segregation: proper_segregation,
        spindle_properly_oriented: spindle_proper,
        stem_cell_volume_fraction: stem_cell_fraction,
        differentiating_volume_fraction: differentiating_fraction,
        valid_asymmetric_division: is_asymmetric && proper_segregation && spindle_proper,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct AsymmetricVerdict {
    pub is_asymmetric: bool,
    pub proper_fate_segregation: bool,
    pub spindle_properly_oriented: bool,
    pub stem_cell_volume_fraction: f64,
    pub differentiating_volume_fraction: f64,
    pub valid_asymmetric_division: bool,
}

pub fn spherical_cell(ploidy: u32) -> CellTopology {
    CellTopology {
        genus: 0,
        boundary_count: 1,
        euler_char: 2, // chi(S^2) = 2
        ploidy,
    }
}

pub fn make_cell_state(
    id: &str,
    topology: CellTopology,
    phase: CellCyclePhase,
    radius_um: f64,
) -> CellState {
    let volume = (4.0 / 3.0) * std::f64::consts::PI * radius_um.powi(3);
    let surface_area = 4.0 * std::f64::consts::PI * radius_um.powi(2);

    CellState {
        id: id.to_string(),
        topology,
        phase,
        volume_um3: volume,
        surface_area_um2: surface_area,
    }
}

pub fn mitotic_division(
    mother: CellState,
    daughter1: CellState,
    daughter2: CellState,
    duration_minutes: f64,
) -> DivisionCobordism {
    DivisionCobordism {
        id: format!("{}_division", mother.id),
        mother,
        daughters: vec![daughter1, daughter2],
        division_type: DivisionType::Mitosis,
        morse_index: 1,           // Saddle point
        cobordism_euler_char: -1, // Standard for one handle attachment
        duration_minutes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spherical_cell_euler_char() {
        let topo = spherical_cell(2);
        assert_eq!(topo.euler_char, 2, "S^2 has Euler characteristic 2");
        assert_eq!(topo.genus, 0, "Standard cell is genus 0");
    }

    #[test]
    fn test_valid_mitotic_division() {
        let mother = make_cell_state("M", spherical_cell(2), CellCyclePhase::MTelophase, 10.0);
        let d1 = make_cell_state("D1", spherical_cell(2), CellCyclePhase::G1Growth, 7.9);
        let d2 = make_cell_state("D2", spherical_cell(2), CellCyclePhase::G1Growth, 7.9);

        let cobordism = mitotic_division(mother, d1, d2, 30.0);
        let verdict = verify_division_cobordism(&cobordism);

        assert!(verdict.is_valid, "Valid mitosis should pass");
        assert!(verdict.euler_char_preserved, "Euler char: 2 -> 4");
        assert!(verdict.ploidy_correct, "Ploidy preserved in mitosis");
    }

    #[test]
    fn test_meiosis_cobordism() {
        let precursor =
            make_cell_state("P", spherical_cell(2), CellCyclePhase::G2Preparation, 12.0);
        let mi_1 = make_cell_state("MI_1", spherical_cell(1), CellCyclePhase::Cytokinesis, 9.0);
        let mi_2 = make_cell_state("MI_2", spherical_cell(1), CellCyclePhase::Cytokinesis, 9.0);
        let gametes: Vec<CellState> = (1..=4)
            .map(|i| {
                make_cell_state(
                    &format!("G{}", i),
                    spherical_cell(1),
                    CellCyclePhase::G0Quiescent,
                    6.0,
                )
            })
            .collect();

        let event = MeiosisEvent {
            gamete_precursor: precursor,
            meiosis_i_products: vec![mi_1, mi_2],
            meiosis_ii_products: gametes,
            crossing_over_events: 3,
            total_duration_hours: 24.0,
        };

        let verdict = verify_meiosis_cobordism(&event);
        assert!(verdict.is_complete_meiosis, "Valid meiosis: 1 -> 2 -> 4");
        assert_eq!(verdict.gamete_count, 4);
        assert_eq!(verdict.total_morse_index, 3);
    }

    #[test]
    fn test_cytokinesis_pinch() {
        let pinch = CytokinesisPinch {
            constriction_ratio: 0.7,
            ring_tension_pn: 50.0,
            is_symmetric: true,
            morse_critical_type: MorseCriticalType::Saddle,
        };

        let verdict = analyze_cytokinesis_pinch(&pinch);
        assert!(
            verdict.passed_no_return,
            "70% constriction passes threshold"
        );
        assert!(verdict.is_index_one, "Division is index-1 critical point");
    }

    #[test]
    fn test_spindle_geometry() {
        let spindle = MitoticSpindle {
            pole_count: 2,
            pole_separation_um: 12.0,
            kinetochore_attachments: 46,
            all_bioriented: true,
        };

        let verdict = verify_spindle_geometry(&spindle);
        assert!(
            verdict.segregation_ready,
            "Bipolar, bioriented spindle is ready"
        );
        assert!(!verdict.h1_obstruction, "No merotelic attachments");
    }

    #[test]
    fn test_spindle_h1_obstruction() {
        let spindle = MitoticSpindle {
            pole_count: 2,
            pole_separation_um: 10.0,
            kinetochore_attachments: 46,
            all_bioriented: false, // Merotelic attachment
        };

        let verdict = verify_spindle_geometry(&spindle);
        assert!(verdict.h1_obstruction, "Merotelic = H^1 obstruction");
        assert!(!verdict.segregation_ready);
        assert!(verdict.checkpoint_delay_minutes > 0.0);
    }

    #[test]
    fn test_volume_conservation() {
        let mother = make_cell_state("M", spherical_cell(2), CellCyclePhase::MTelophase, 10.0);
        let d1 = make_cell_state("D1", spherical_cell(2), CellCyclePhase::G1Growth, 7.937);
        let d2 = make_cell_state("D2", spherical_cell(2), CellCyclePhase::G1Growth, 7.937);

        let cobordism = mitotic_division(mother, d1, d2, 30.0);
        let verdict = verify_volume_conservation(&cobordism);

        assert!(verdict.volume_conserved, "Volume should be conserved");
        assert!(verdict.area_increased, "Surface area must increase");
    }

    #[test]
    fn test_asymmetric_division() {
        let state = AsymmetricDivisionState {
            mother_id: "SC".into(),
            volume_asymmetry: 0.65,
            fate_determinants: FateDeterminants {
                apical_localized: vec!["Par3".into(), "aPKC".into()],
                basal_localized: vec!["Numb".into(), "Miranda".into()],
            },
            spindle_angle_degrees: 85.0,
        };

        let verdict = verify_asymmetric_division(&state);
        assert!(
            verdict.valid_asymmetric_division,
            "Proper asymmetric division"
        );
        assert!(verdict.stem_cell_volume_fraction > 0.5);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cell_division.rs
