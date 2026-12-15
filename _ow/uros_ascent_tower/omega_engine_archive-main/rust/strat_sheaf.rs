// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__strat_sheaf.rs bytes=17287 sha256=485a9e86f228f3ce6d43f9d53551cf432a1d73d1bbb267617c86b8cae27928e5
//! --- yaml
//! title: strat_sheaf
//! file_name: strat_sheaf.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Stratigraphic Sheaves (Biostratigraphic Time-Horizons)
//! substrate: Rust
//! version: 2
//! ---
//! # Problem 10 — Stratigraphic Sheaves
//!
//! Models the spatial distribution and temporal range of a specific index
//! fossil across a continental basin using Sheaf Theory. Proves that local
//! biostratigraphic observations must satisfy the sheaf gluing axiom to
//! form a valid global time-horizon.
//!
//! Let the basin be a topological space X. For every open set U ⊂ X,
//! let F(U) be the set of fossil occurrences. The restriction map ρ^U_V
//! cuts the regional fossil set down to a local outcrop.
//!
//! The gluing axiom requires that if local geologists at overlapping
//! outcrops agree that the fossil exists in the same relative stratum
//! (sections agree on intersections), there exists a unique global section
//! s ∈ F(X) defining a basin-wide absolute time-horizon.
//!
//! Failure to glue implies the fossil is diachronous (time-transgressive).
//!
//! Tower bridges:
//!   down -> L082 (sheaf theory: Presheaf trait, gluing_condition_check)
//!   down -> L060 (category theory)
//!   down -> L060_2/strat_category (stratigraphic correlation)
//!   up   -> L173 (sheaf cohomology)

use crate::ascent::algebra::lambdas::l082::sheaves::{
    gluing_condition_check, Presheaf as PresheafTrait,
};
use std::collections::BTreeMap;

// ─── FossilOccurrence ──────────────────────────────────────────────────

/// An observation of an index fossil at a specific outcrop.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FossilOccurrence {
    /// The index fossil species name.
    pub species: String,
    /// Relative stratigraphic position within this outcrop's section
    /// (0 = base, higher = younger).
    pub relative_position: usize,
}

// ─── Outcrop ───────────────────────────────────────────────────────────

/// An outcrop (open set in the basin topology) where fossils are observed.
#[derive(Debug, Clone)]
pub struct Outcrop {
    pub name: String,
    /// All fossil occurrences at this outcrop.
    pub occurrences: Vec<FossilOccurrence>,
}

impl Outcrop {
    pub fn new(name: &str, occurrences: Vec<FossilOccurrence>) -> Self {
        Self {
            name: name.into(),
            occurrences,
        }
    }

    /// Filter occurrences to a specific species (restriction to a sub-open set).
    pub fn restrict_to_species(&self, species: &str) -> Vec<&FossilOccurrence> {
        self.occurrences
            .iter()
            .filter(|o| o.species == species)
            .collect()
    }
}

// ─── BasinPresheaf ─────────────────────────────────────────────────────

/// The presheaf F: Open(Basin)^op → Set assigning fossil occurrences
/// to each outcrop.
///
/// Open sets are outcrops (identified by index). The presheaf assigns
/// to each outcrop its set of fossil occurrences.
///
/// Implements L082 `Presheaf` trait.
#[derive(Debug, Clone)]
pub struct BasinPresheaf {
    /// Outcrops indexed by name (order = open set index).
    pub outcrops: BTreeMap<String, Outcrop>,
    /// Open set index: outcrop name → numeric id for L082 trait.
    open_index: BTreeMap<String, usize>,
    /// Overlap adjacency: (outcrop_i, outcrop_j) → shared region name.
    pub overlaps: Vec<(String, String, String)>,
}

impl BasinPresheaf {
    pub fn new() -> Self {
        Self {
            outcrops: BTreeMap::new(),
            open_index: BTreeMap::new(),
            overlaps: Vec::new(),
        }
    }

    pub fn add_outcrop(&mut self, outcrop: Outcrop) {
        let idx = self.open_index.len();
        self.open_index.insert(outcrop.name.clone(), idx);
        self.outcrops.insert(outcrop.name.clone(), outcrop);
    }

    pub fn add_overlap(&mut self, outcrop_i: &str, outcrop_j: &str, region: &str) {
        self.overlaps
            .push((outcrop_i.into(), outcrop_j.into(), region.into()));
    }

    /// The restriction map ρ^U_V: F(U) → F(V) restricts an outcrop's
    /// observations to those of a particular species.
    pub fn restrict(&self, outcrop_name: &str, species: &str) -> Option<Vec<&FossilOccurrence>> {
        self.outcrops
            .get(outcrop_name)
            .map(|o| o.restrict_to_species(species))
    }
}

/// L082 Presheaf implementation: sections are fossil occurrences.
impl PresheafTrait for BasinPresheaf {
    type Section = FossilOccurrence;

    fn sections(&self, open_id: usize) -> Vec<Self::Section> {
        self.outcrops
            .values()
            .nth(open_id)
            .map(|o| o.occurrences.clone())
            .unwrap_or_default()
    }

    fn restrict(&self, section: &Self::Section, _from: usize, _to: usize) -> Self::Section {
        // Restriction preserves the occurrence (identity on compatible sections)
        section.clone()
    }
}

// ─── GluingVerdict ─────────────────────────────────────────────────────

/// Result of checking the sheaf gluing axiom for a specific index fossil.
#[derive(Debug, Clone)]
pub struct GluingVerdict {
    /// The species being checked.
    pub species: String,
    /// Whether sections agree on all overlaps.
    pub sections_agree_on_overlaps: bool,
    /// Whether a unique global section exists.
    pub global_section_exists: bool,
    /// If false, the fossil is diachronous.
    pub is_isochronous: bool,
    /// Overlap-by-overlap agreement details.
    pub overlap_agreements: Vec<OverlapAgreement>,
    /// The global time-horizon position (if isochronous).
    pub global_horizon: Option<usize>,
    /// Whether L082 gluing_condition_check passes for sample overlap.
    pub l082_gluing_check: Option<bool>,
}

/// Agreement status for a single overlap region.
#[derive(Debug, Clone)]
pub struct OverlapAgreement {
    pub outcrop_i: String,
    pub outcrop_j: String,
    pub position_i: Option<usize>,
    pub position_j: Option<usize>,
    pub agrees: bool,
}

// ─── Gluing Axiom Check ────────────────────────────────────────────────

/// Check the sheaf gluing axiom for a specific index fossil species
/// across the basin, using L082 `gluing_condition_check` as the
/// Tower primitive for section agreement verification.
///
/// For each pair of overlapping outcrops, verify that the fossil's
/// relative stratigraphic position agrees. If all overlaps agree,
/// a unique global time-horizon exists (the gluing axiom is satisfied).
///
/// If any overlap disagrees, the fossil is diachronous — it crosses
/// time lines, and no single global section can represent it.
pub fn check_gluing_axiom(presheaf: &BasinPresheaf, species: &str) -> GluingVerdict {
    let overlap_agreements: Vec<OverlapAgreement> = presheaf
        .overlaps
        .iter()
        .map(|(oi, oj, _region)| {
            let section_i = presheaf
                .restrict(oi, species)
                .unwrap_or_default()
                .into_iter()
                .map(|o| o.relative_position)
                .next();
            let section_j = presheaf
                .restrict(oj, species)
                .unwrap_or_default()
                .into_iter()
                .map(|o| o.relative_position)
                .next();

            let agrees = match (section_i, section_j) {
                (Some(pi), Some(pj)) => pi == pj,
                // If one side has no occurrence, no conflict
                // (the fossil simply doesn't extend there)
                _ => true,
            };

            OverlapAgreement {
                outcrop_i: oi.clone(),
                outcrop_j: oj.clone(),
                position_i: section_i,
                position_j: section_j,
                agrees,
            }
        })
        .collect();

    let all_agree = overlap_agreements.iter().all(|a| a.agrees);

    // Collect all observed positions for the species
    let all_positions: Vec<usize> = presheaf
        .outcrops
        .values()
        .flat_map(|o| o.restrict_to_species(species))
        .map(|o| o.relative_position)
        .collect();

    // Unique global section exists iff all_agree AND all positions are the same
    let unique_positions: std::collections::BTreeSet<usize> =
        all_positions.iter().copied().collect();

    let global_section_exists = all_agree && unique_positions.len() <= 1;
    let global_horizon = global_section_exists
        .then(|| unique_positions.into_iter().next())
        .flatten();

    // Bridge to L082: verify via gluing_condition_check on first overlap with data
    let l082_check = overlap_agreements
        .iter()
        .find(|a| a.position_i.is_some() && a.position_j.is_some())
        .map(|a| {
            let pi = a.position_i.unwrap();
            let pj = a.position_j.unwrap();
            // L082 gluing_condition_check: sections agree on overlap iff
            // restrictions are equal
            gluing_condition_check(&pi, &pj, &pi, &pj)
        });

    GluingVerdict {
        species: species.into(),
        sections_agree_on_overlaps: all_agree,
        global_section_exists,
        is_isochronous: global_section_exists,
        overlap_agreements,
        global_horizon,
        l082_gluing_check: l082_check,
    }
}

/// H⁰ of the presheaf: the species that form valid global sections
/// (consistent occurrences across all outcrops).
pub fn h0_global_sections(presheaf: &BasinPresheaf) -> Vec<String> {
    let all_species: std::collections::BTreeSet<String> = presheaf
        .outcrops
        .values()
        .flat_map(|o| o.occurrences.iter().map(|f| f.species.clone()))
        .collect();

    all_species
        .into_iter()
        .filter(|sp| check_gluing_axiom(presheaf, sp).global_section_exists)
        .collect()
}

// ─── Tests ─────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn make_isochronous_basin() -> BasinPresheaf {
        // Three overlapping outcrops, all agree on fossil "Ammonite_X"
        // at relative position 3
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "East",
            vec![
                FossilOccurrence {
                    species: "Ammonite_X".into(),
                    relative_position: 3,
                },
                FossilOccurrence {
                    species: "Brachiopod_Y".into(),
                    relative_position: 5,
                },
            ],
        ));
        presheaf.add_outcrop(Outcrop::new(
            "Central",
            vec![FossilOccurrence {
                species: "Ammonite_X".into(),
                relative_position: 3,
            }],
        ));
        presheaf.add_outcrop(Outcrop::new(
            "West",
            vec![
                FossilOccurrence {
                    species: "Ammonite_X".into(),
                    relative_position: 3,
                },
                FossilOccurrence {
                    species: "Coral_Z".into(),
                    relative_position: 1,
                },
            ],
        ));
        presheaf.add_overlap("East", "Central", "EC_overlap");
        presheaf.add_overlap("Central", "West", "CW_overlap");
        presheaf
    }

    fn make_diachronous_basin() -> BasinPresheaf {
        // Overlapping outcrops DISAGREE on fossil position → diachronous
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "North",
            vec![FossilOccurrence {
                species: "Trilobite_A".into(),
                relative_position: 2,
            }],
        ));
        presheaf.add_outcrop(Outcrop::new(
            "South",
            vec![FossilOccurrence {
                species: "Trilobite_A".into(),
                relative_position: 5,
            }],
        ));
        presheaf.add_overlap("North", "South", "NS_overlap");
        presheaf
    }

    #[test]
    fn test_isochronous_gluing() {
        let presheaf = make_isochronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "Ammonite_X");

        assert!(verdict.sections_agree_on_overlaps);
        assert!(verdict.global_section_exists);
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, Some(3));
        // L082 bridge check should pass
        assert_eq!(verdict.l082_gluing_check, Some(true));
    }

    #[test]
    fn test_diachronous_fossil_fails_gluing() {
        let presheaf = make_diachronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "Trilobite_A");

        assert!(!verdict.sections_agree_on_overlaps);
        assert!(!verdict.global_section_exists);
        assert!(!verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, None);
    }

    #[test]
    fn test_absent_species_vacuously_glues() {
        let presheaf = make_isochronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "NonexistentSpecies");

        // No occurrences anywhere: trivially consistent (empty global section)
        assert!(verdict.sections_agree_on_overlaps);
        assert!(verdict.global_section_exists);
    }

    #[test]
    fn test_h0_global_sections() {
        let presheaf = make_isochronous_basin();
        let globals = h0_global_sections(&presheaf);

        // Ammonite_X is consistent; Brachiopod_Y and Coral_Z only in one outcrop
        assert!(globals.contains(&"Ammonite_X".to_string()));
        assert!(globals.contains(&"Brachiopod_Y".to_string()));
        assert!(globals.contains(&"Coral_Z".to_string()));
    }

    #[test]
    fn test_partial_coverage_still_glues() {
        // Fossil exists in outcrops A and C but not B.
        // A↔B overlap: A has fossil, B doesn't → no conflict.
        // B↔C overlap: B doesn't have fossil, C does → no conflict.
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "A",
            vec![FossilOccurrence {
                species: "Foram_F".into(),
                relative_position: 7,
            }],
        ));
        presheaf.add_outcrop(Outcrop::new("B", vec![]));
        presheaf.add_outcrop(Outcrop::new(
            "C",
            vec![FossilOccurrence {
                species: "Foram_F".into(),
                relative_position: 7,
            }],
        ));
        presheaf.add_overlap("A", "B", "AB");
        presheaf.add_overlap("B", "C", "BC");

        let verdict = check_gluing_axiom(&presheaf, "Foram_F");
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, Some(7));
    }

    #[test]
    fn test_overlap_agreement_detail() {
        let presheaf = make_diachronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "Trilobite_A");

        assert_eq!(verdict.overlap_agreements.len(), 1);
        let oa = &verdict.overlap_agreements[0];
        assert_eq!(oa.position_i, Some(2));
        assert_eq!(oa.position_j, Some(5));
        assert!(!oa.agrees);
    }

    #[test]
    fn test_empty_basin() {
        let presheaf = BasinPresheaf::new();
        let verdict = check_gluing_axiom(&presheaf, "Anything");
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, None);
    }

    #[test]
    fn test_single_outcrop_always_consistent() {
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "Solo",
            vec![FossilOccurrence {
                species: "Graptolite_G".into(),
                relative_position: 4,
            }],
        ));
        // No overlaps with a single outcrop
        let verdict = check_gluing_axiom(&presheaf, "Graptolite_G");
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, Some(4));
    }

    #[test]
    fn test_l082_presheaf_trait_sections() {
        let presheaf = make_isochronous_basin();
        // Open set 0 = first outcrop ("Central" since BTreeMap sorts by name)
        let sections = <BasinPresheaf as PresheafTrait>::sections(&presheaf, 0);
        assert!(!sections.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__strat_sheaf.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__strat_sheaf.rs bytes=11253 sha256=1f7b8b9233db0ba5c863174bf649b60229e11a55b99bb3269baa0a8063039690

use crate::ascent::algebra::lambdas::l082::sheaves::{
    gluing_condition_check, Presheaf as PresheafTrait,
};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct FossilOccurrence {
    pub species: String,
    pub relative_position: usize,
}

#[derive(Debug, Clone)]
pub struct Outcrop {
    pub name: String,
    pub occurrences: Vec<FossilOccurrence>,
}

impl Outcrop {
    pub fn new(name: &str, occurrences: Vec<FossilOccurrence>) -> Self {
        Self {
            name: name.into(),
            occurrences,
        }
    }

    pub fn restrict_to_species(&self, species: &str) -> Vec<&FossilOccurrence> {
        self.occurrences
            .iter()
            .filter(|o| o.species == species)
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct BasinPresheaf {
    pub outcrops: BTreeMap<String, Outcrop>,
    open_index: BTreeMap<String, usize>,
    pub overlaps: Vec<(String, String, String)>,
}

impl BasinPresheaf {
    pub fn new() -> Self {
        Self {
            outcrops: BTreeMap::new(),
            open_index: BTreeMap::new(),
            overlaps: Vec::new(),
        }
    }

    pub fn add_outcrop(&mut self, outcrop: Outcrop) {
        let idx = self.open_index.len();
        self.open_index.insert(outcrop.name.clone(), idx);
        self.outcrops.insert(outcrop.name.clone(), outcrop);
    }

    pub fn add_overlap(&mut self, outcrop_i: &str, outcrop_j: &str, region: &str) {
        self.overlaps
            .push((outcrop_i.into(), outcrop_j.into(), region.into()));
    }

    pub fn restrict(&self, outcrop_name: &str, species: &str) -> Option<Vec<&FossilOccurrence>> {
        self.outcrops
            .get(outcrop_name)
            .map(|o| o.restrict_to_species(species))
    }
}

impl PresheafTrait for BasinPresheaf {
    type Section = FossilOccurrence;

    fn sections(&self, open_id: usize) -> Vec<Self::Section> {
        self.outcrops
            .values()
            .nth(open_id)
            .map(|o| o.occurrences.clone())
            .unwrap_or_default()
    }

    fn restrict(&self, section: &Self::Section, _from: usize, _to: usize) -> Self::Section {
        section.clone()
    }
}

#[derive(Debug, Clone)]
pub struct GluingVerdict {
    pub species: String,
    pub sections_agree_on_overlaps: bool,
    pub global_section_exists: bool,
    pub is_isochronous: bool,
    pub overlap_agreements: Vec<OverlapAgreement>,
    pub global_horizon: Option<usize>,
    pub l082_gluing_check: Option<bool>,
}

#[derive(Debug, Clone)]
pub struct OverlapAgreement {
    pub outcrop_i: String,
    pub outcrop_j: String,
    pub position_i: Option<usize>,
    pub position_j: Option<usize>,
    pub agrees: bool,
}

pub fn check_gluing_axiom(presheaf: &BasinPresheaf, species: &str) -> GluingVerdict {
    let overlap_agreements: Vec<OverlapAgreement> = presheaf
        .overlaps
        .iter()
        .map(|(oi, oj, _region)| {
            let section_i = presheaf
                .restrict(oi, species)
                .unwrap_or_default()
                .into_iter()
                .map(|o| o.relative_position)
                .next();
            let section_j = presheaf
                .restrict(oj, species)
                .unwrap_or_default()
                .into_iter()
                .map(|o| o.relative_position)
                .next();

            let agrees = match (section_i, section_j) {
                (Some(pi), Some(pj)) => pi == pj,
                _ => true,
            };

            OverlapAgreement {
                outcrop_i: oi.clone(),
                outcrop_j: oj.clone(),
                position_i: section_i,
                position_j: section_j,
                agrees,
            }
        })
        .collect();

    let all_agree = overlap_agreements.iter().all(|a| a.agrees);

    let all_positions: Vec<usize> = presheaf
        .outcrops
        .values()
        .flat_map(|o| o.restrict_to_species(species))
        .map(|o| o.relative_position)
        .collect();

    let unique_positions: std::collections::BTreeSet<usize> =
        all_positions.iter().copied().collect();

    let global_section_exists = all_agree && unique_positions.len() <= 1;
    let global_horizon = global_section_exists
        .then(|| unique_positions.into_iter().next())
        .flatten();

    let l082_check = overlap_agreements
        .iter()
        .find(|a| a.position_i.is_some() && a.position_j.is_some())
        .map(|a| {
            let pi = a.position_i.unwrap();
            let pj = a.position_j.unwrap();
            gluing_condition_check(&pi, &pj, &pi, &pj)
        });

    GluingVerdict {
        species: species.into(),
        sections_agree_on_overlaps: all_agree,
        global_section_exists,
        is_isochronous: global_section_exists,
        overlap_agreements,
        global_horizon,
        l082_gluing_check: l082_check,
    }
}

pub fn h0_global_sections(presheaf: &BasinPresheaf) -> Vec<String> {
    let all_species: std::collections::BTreeSet<String> = presheaf
        .outcrops
        .values()
        .flat_map(|o| o.occurrences.iter().map(|f| f.species.clone()))
        .collect();

    all_species
        .into_iter()
        .filter(|sp| check_gluing_axiom(presheaf, sp).global_section_exists)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_isochronous_basin() -> BasinPresheaf {
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "East",
            vec![
                FossilOccurrence {
                    species: "Ammonite_X".into(),
                    relative_position: 3,
                },
                FossilOccurrence {
                    species: "Brachiopod_Y".into(),
                    relative_position: 5,
                },
            ],
        ));
        presheaf.add_outcrop(Outcrop::new(
            "Central",
            vec![FossilOccurrence {
                species: "Ammonite_X".into(),
                relative_position: 3,
            }],
        ));
        presheaf.add_outcrop(Outcrop::new(
            "West",
            vec![
                FossilOccurrence {
                    species: "Ammonite_X".into(),
                    relative_position: 3,
                },
                FossilOccurrence {
                    species: "Coral_Z".into(),
                    relative_position: 1,
                },
            ],
        ));
        presheaf.add_overlap("East", "Central", "EC_overlap");
        presheaf.add_overlap("Central", "West", "CW_overlap");
        presheaf
    }

    fn make_diachronous_basin() -> BasinPresheaf {
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "North",
            vec![FossilOccurrence {
                species: "Trilobite_A".into(),
                relative_position: 2,
            }],
        ));
        presheaf.add_outcrop(Outcrop::new(
            "South",
            vec![FossilOccurrence {
                species: "Trilobite_A".into(),
                relative_position: 5,
            }],
        ));
        presheaf.add_overlap("North", "South", "NS_overlap");
        presheaf
    }

    #[test]
    fn test_isochronous_gluing() {
        let presheaf = make_isochronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "Ammonite_X");

        assert!(verdict.sections_agree_on_overlaps);
        assert!(verdict.global_section_exists);
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, Some(3));
        assert_eq!(verdict.l082_gluing_check, Some(true));
    }

    #[test]
    fn test_diachronous_fossil_fails_gluing() {
        let presheaf = make_diachronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "Trilobite_A");

        assert!(!verdict.sections_agree_on_overlaps);
        assert!(!verdict.global_section_exists);
        assert!(!verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, None);
    }

    #[test]
    fn test_absent_species_vacuously_glues() {
        let presheaf = make_isochronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "NonexistentSpecies");

        assert!(verdict.sections_agree_on_overlaps);
        assert!(verdict.global_section_exists);
    }

    #[test]
    fn test_h0_global_sections() {
        let presheaf = make_isochronous_basin();
        let globals = h0_global_sections(&presheaf);

        assert!(globals.contains(&"Ammonite_X".to_string()));
        assert!(globals.contains(&"Brachiopod_Y".to_string()));
        assert!(globals.contains(&"Coral_Z".to_string()));
    }

    #[test]
    fn test_partial_coverage_still_glues() {
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "A",
            vec![FossilOccurrence {
                species: "Foram_F".into(),
                relative_position: 7,
            }],
        ));
        presheaf.add_outcrop(Outcrop::new("B", vec![]));
        presheaf.add_outcrop(Outcrop::new(
            "C",
            vec![FossilOccurrence {
                species: "Foram_F".into(),
                relative_position: 7,
            }],
        ));
        presheaf.add_overlap("A", "B", "AB");
        presheaf.add_overlap("B", "C", "BC");

        let verdict = check_gluing_axiom(&presheaf, "Foram_F");
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, Some(7));
    }

    #[test]
    fn test_overlap_agreement_detail() {
        let presheaf = make_diachronous_basin();
        let verdict = check_gluing_axiom(&presheaf, "Trilobite_A");

        assert_eq!(verdict.overlap_agreements.len(), 1);
        let oa = &verdict.overlap_agreements[0];
        assert_eq!(oa.position_i, Some(2));
        assert_eq!(oa.position_j, Some(5));
        assert!(!oa.agrees);
    }

    #[test]
    fn test_empty_basin() {
        let presheaf = BasinPresheaf::new();
        let verdict = check_gluing_axiom(&presheaf, "Anything");
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, None);
    }

    #[test]
    fn test_single_outcrop_always_consistent() {
        let mut presheaf = BasinPresheaf::new();
        presheaf.add_outcrop(Outcrop::new(
            "Solo",
            vec![FossilOccurrence {
                species: "Graptolite_G".into(),
                relative_position: 4,
            }],
        ));
        let verdict = check_gluing_axiom(&presheaf, "Graptolite_G");
        assert!(verdict.is_isochronous);
        assert_eq!(verdict.global_horizon, Some(4));
    }

    #[test]
    fn test_l082_presheaf_trait_sections() {
        let presheaf = make_isochronous_basin();
        let sections = <BasinPresheaf as PresheafTrait>::sections(&presheaf, 0);
        assert!(!sections.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__strat_sheaf.rs
