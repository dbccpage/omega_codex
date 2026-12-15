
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
