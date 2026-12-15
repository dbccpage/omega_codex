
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
