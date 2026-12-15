use nalgebra::DMatrix;
use std::collections::{BTreeMap, BTreeSet};

/// Local section over a context with finite signed proposition assignments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalSection {
    pub context: String,
    pub assignments: BTreeMap<String, i8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SectionDisagreement {
    pub left_context: String,
    pub right_context: String,
    pub proposition: String,
    pub left_value: i8,
    pub right_value: i8,
}

/// Exact finite-context gluing witness for a constant proposition presheaf.
///
/// If `global_section` is present, all local sections glue. If it is absent,
/// `disagreements` records the local overlap failures and `cech_one_cochain`
/// records their signed differences by overlap row and proposition column.
#[derive(Debug, Clone)]
pub struct SheafContextualityWitness {
    pub propositions: Vec<String>,
    pub overlap_rows: Vec<(usize, usize)>,
    pub cech_one_cochain: DMatrix<f64>,
    pub disagreements: Vec<SectionDisagreement>,
    pub global_section: Option<BTreeMap<String, i8>>,
}

pub fn sheaf_contextuality_detector(
    sections: &[LocalSection],
) -> Result<SheafContextualityWitness, String> {
    validate_assignments(sections)?;

    let propositions = collect_propositions(sections);
    let prop_index = propositions
        .iter()
        .enumerate()
        .map(|(i, p)| (p.clone(), i))
        .collect::<BTreeMap<_, _>>();

    let mut overlap_rows = Vec::new();
    let mut rows = Vec::new();
    let mut disagreements = Vec::new();

    for i in 0..sections.len() {
        for j in (i + 1)..sections.len() {
            let mut row = vec![0.0; propositions.len()];
            let mut has_overlap = false;
            for (prop, left_value) in &sections[i].assignments {
                if let Some(right_value) = sections[j].assignments.get(prop) {
                    has_overlap = true;
                    let col = prop_index[prop];
                    row[col] = (*left_value as f64) - (*right_value as f64);
                    if left_value != right_value {
                        disagreements.push(SectionDisagreement {
                            left_context: sections[i].context.clone(),
                            right_context: sections[j].context.clone(),
                            proposition: prop.clone(),
                            left_value: *left_value,
                            right_value: *right_value,
                        });
                    }
                }
            }
            if has_overlap {
                overlap_rows.push((i, j));
                rows.extend(row);
            }
        }
    }

    let cech_one_cochain = if overlap_rows.is_empty() {
        DMatrix::zeros(0, propositions.len())
    } else {
        DMatrix::from_row_slice(overlap_rows.len(), propositions.len(), &rows)
    };

    let global_section = disagreements.is_empty().then(|| {
        let mut global = BTreeMap::new();
        for section in sections {
            for (prop, value) in &section.assignments {
                global.entry(prop.clone()).or_insert(*value);
            }
        }
        global
    });

    Ok(SheafContextualityWitness {
        propositions,
        overlap_rows,
        cech_one_cochain,
        disagreements,
        global_section,
    })
}

fn validate_assignments(sections: &[LocalSection]) -> Result<(), String> {
    for section in sections {
        for (prop, value) in &section.assignments {
            if prop.is_empty() {
                return Err("proposition names must be nonempty".to_string());
            }
            if !matches!(*value, -1 | 0 | 1) {
                return Err(format!(
                    "assignment for proposition '{}' must be -1, 0, or 1",
                    prop
                ));
            }
        }
    }
    Ok(())
}

fn collect_propositions(sections: &[LocalSection]) -> Vec<String> {
    let mut props = BTreeSet::new();
    for section in sections {
        props.extend(section.assignments.keys().cloned());
    }
    props.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_overlap_disagreement() {
        let left = LocalSection {
            context: "a".into(),
            assignments: BTreeMap::from([("p".into(), 1)]),
        };
        let right = LocalSection {
            context: "b".into(),
            assignments: BTreeMap::from([("p".into(), -1)]),
        };

        let witness = sheaf_contextuality_detector(&[left, right]).unwrap();

        assert_eq!(witness.disagreements.len(), 1);
        assert!(witness.global_section.is_none());
        assert_eq!(witness.cech_one_cochain[(0, 0)], 2.0);
    }
}
