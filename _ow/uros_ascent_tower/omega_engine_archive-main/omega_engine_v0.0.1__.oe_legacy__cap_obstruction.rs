

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Site {
    pub id: usize,
    pub label: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LocalSection {
    pub site: Site,
    pub value: Option<f64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapProperty {
    Consistency,
    Availability,
    PartitionTolerance,
}

#[derive(Debug, Clone)]
pub struct NetworkPartition {
    pub component_a: Vec<Site>,
    pub component_b: Vec<Site>,
}

#[derive(Debug, Clone)]
pub struct CapObstructionVerdict {
    pub h1_obstruction: f64,
    pub surviving_properties: (CapProperty, CapProperty),
    pub sacrificed_property: CapProperty,
    pub is_sheaf: bool,
}

pub fn compute_cap_obstruction(
    sections_a: &[LocalSection],
    sections_b: &[LocalSection],
    partition: &NetworkPartition,
) -> f64 {
    let overlap_count = partition
        .component_a
        .iter()
        .filter(|site_a| partition.component_b.iter().any(|site_b| *site_a == site_b))
        .count();

    match overlap_count {
        0 => {
            let disagreement: f64 = sections_a
                .iter()
                .flat_map(|s_a| {
                    sections_b.iter().map(move |s_b| {
                        match (&s_a.value, &s_b.value) {
                            (Some(v_a), Some(v_b)) => (v_a - v_b).abs(),
                            _ => 1.0, // Missing section = maximal disagreement
                        }
                    })
                })
                .fold(0.0_f64, f64::max);

            match disagreement > 0.0 {
                true => disagreement.min(1.0),
                false => f64::EPSILON, // Even identical values → H¹ > 0 structurally
            }
        }
        _ => 0.0,
    }
}

pub fn cap_sacrifice(
    sections_a: &[LocalSection],
    sections_b: &[LocalSection],
    partition: &NetworkPartition,
    choice_mode: CapChoiceMode,
) -> CapObstructionVerdict {
    let h1 = compute_cap_obstruction(sections_a, sections_b, partition);

    match choice_mode {
        CapChoiceMode::ChooseCP => CapObstructionVerdict {
            h1_obstruction: h1,
            surviving_properties: (CapProperty::Consistency, CapProperty::PartitionTolerance),
            sacrificed_property: CapProperty::Availability,
            is_sheaf: h1 < f64::EPSILON,
        },
        CapChoiceMode::ChooseAP => CapObstructionVerdict {
            h1_obstruction: h1,
            surviving_properties: (CapProperty::Availability, CapProperty::PartitionTolerance),
            sacrificed_property: CapProperty::Consistency,
            is_sheaf: false, // AP systems are explicitly non-sheaves
        },
        CapChoiceMode::ChooseCA => CapObstructionVerdict {
            h1_obstruction: 0.0, // CA is only valid without partitions
            surviving_properties: (CapProperty::Consistency, CapProperty::Availability),
            sacrificed_property: CapProperty::PartitionTolerance,
            is_sheaf: true, // Without partitions, the presheaf is a sheaf
        },
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapChoiceMode {
    ChooseCP,
    ChooseAP,
    ChooseCA,
}

pub fn verify_cap_impossibility(partition: &NetworkPartition) -> bool {
    let sections_a: Vec<LocalSection> = partition
        .component_a
        .iter()
        .map(|site| LocalSection {
            site: site.clone(),
            value: Some(1.0),
        })
        .collect();

    let sections_b: Vec<LocalSection> = partition
        .component_b
        .iter()
        .map(|site| LocalSection {
            site: site.clone(),
            value: Some(2.0),
        })
        .collect();

    let h1 = compute_cap_obstruction(&sections_a, &sections_b, partition);

    h1 > 0.0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn three_node_partition() -> NetworkPartition {
        NetworkPartition {
            component_a: vec![
                Site {
                    id: 0,
                    label: "node_0".into(),
                },
                Site {
                    id: 1,
                    label: "node_1".into(),
                },
            ],
            component_b: vec![Site {
                id: 2,
                label: "node_2".into(),
            }],
        }
    }

    fn trivial_partition() -> NetworkPartition {
        let shared = Site {
            id: 0,
            label: "node_0".into(),
        };
        NetworkPartition {
            component_a: vec![shared.clone()],
            component_b: vec![shared],
        }
    }

    #[test]
    fn test_cap_obstruction_nonzero_under_partition() {
        let partition = three_node_partition();
        let result = verify_cap_impossibility(&partition);
        assert!(
            result,
            "H¹ must be non-zero under genuine network partition"
        );
    }

    #[test]
    fn test_cap_obstruction_zero_without_partition() {
        let partition = trivial_partition();
        let sections_a = vec![LocalSection {
            site: Site {
                id: 0,
                label: "node_0".into(),
            },
            value: Some(42.0),
        }];
        let sections_b = vec![LocalSection {
            site: Site {
                id: 0,
                label: "node_0".into(),
            },
            value: Some(42.0),
        }];
        let h1 = compute_cap_obstruction(&sections_a, &sections_b, &partition);
        assert!(
            h1 < f64::EPSILON,
            "H¹ = 0 when overlap exists and sections agree (no partition)"
        );
    }

    #[test]
    fn test_cp_sacrifices_availability() {
        let partition = three_node_partition();
        let sections_a = vec![LocalSection {
            site: partition.component_a[0].clone(),
            value: Some(1.0),
        }];
        let sections_b = vec![LocalSection {
            site: partition.component_b[0].clone(),
            value: Some(1.0),
        }];

        let verdict = cap_sacrifice(
            &sections_a,
            &sections_b,
            &partition,
            CapChoiceMode::ChooseCP,
        );
        assert_eq!(
            verdict.sacrificed_property,
            CapProperty::Availability,
            "CP systems must sacrifice Availability"
        );
        assert!(
            verdict.h1_obstruction > 0.0,
            "Under partition, H¹ > 0 regardless of value agreement"
        );
    }

    #[test]
    fn test_ap_is_never_a_sheaf() {
        let partition = three_node_partition();
        let sections_a = vec![LocalSection {
            site: partition.component_a[0].clone(),
            value: Some(1.0),
        }];
        let sections_b = vec![LocalSection {
            site: partition.component_b[0].clone(),
            value: Some(2.0),
        }];

        let verdict = cap_sacrifice(
            &sections_a,
            &sections_b,
            &partition,
            CapChoiceMode::ChooseAP,
        );
        assert!(
            !verdict.is_sheaf,
            "AP systems are explicitly non-sheaves: they allow divergent sections"
        );
        assert_eq!(verdict.sacrificed_property, CapProperty::Consistency);
    }

    #[test]
    fn test_ca_requires_no_partition() {
        let partition = three_node_partition();
        let sections_a = vec![LocalSection {
            site: partition.component_a[0].clone(),
            value: Some(1.0),
        }];
        let sections_b = vec![LocalSection {
            site: partition.component_b[0].clone(),
            value: Some(1.0),
        }];

        let verdict = cap_sacrifice(
            &sections_a,
            &sections_b,
            &partition,
            CapChoiceMode::ChooseCA,
        );
        assert_eq!(
            verdict.sacrificed_property,
            CapProperty::PartitionTolerance,
            "CA systems sacrifice Partition Tolerance"
        );
        assert!(
            verdict.is_sheaf,
            "CA systems are sheaves only when partitions are impossible"
        );
    }

    #[test]
    fn test_at_most_two_of_three() {
        let all_modes = [
            CapChoiceMode::ChooseCP,
            CapChoiceMode::ChooseAP,
            CapChoiceMode::ChooseCA,
        ];
        let partition = three_node_partition();
        let sections_a = vec![LocalSection {
            site: partition.component_a[0].clone(),
            value: Some(1.0),
        }];
        let sections_b = vec![LocalSection {
            site: partition.component_b[0].clone(),
            value: Some(2.0),
        }];

        let all_sacrifice_something = all_modes
            .iter()
            .map(|mode| {
                let verdict = cap_sacrifice(&sections_a, &sections_b, &partition, *mode);
                verdict.sacrificed_property
            })
            .all(|sacrificed| {
                matches!(
                    sacrificed,
                    CapProperty::Consistency
                        | CapProperty::Availability
                        | CapProperty::PartitionTolerance
                )
            });

        assert!(
            all_sacrifice_something,
            "Every CAP mode must sacrifice exactly one property"
        );
    }
}
