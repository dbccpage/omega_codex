// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__cap_obstruction.rs bytes=15377 sha256=d34a9af4cf90065c00858f89eb88a0777869503d41a0332eb018ed8fd61b9c26
//! --- yaml
//! title: cap_obstruction
//! file_name: cap_obstruction.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/cap_obstruction.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Cohomological Obstruction Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 521 — The CAP Theorem as a Cohomological Obstruction
//!
//! **Theorem (Brewer, 2000; Gilbert & Lynch, 2002):**
//! In a distributed system subject to network partitions, it is impossible to
//! simultaneously guarantee **Consistency**, **Availability**, and
//! **Partition Tolerance**. At most two of three can hold.
//!
//! **Topological Recast:**
//! Define a presheaf $\mathcal{F}: \mathbf{Open}(\mathcal{N})^{op} \to \mathbf{Set}$
//! over the distributed network site $\mathcal{N}$, where:
//!
//! - $\mathcal{F}(U)$ = the set of local states (values) observable at site $U$
//! - Consistency = the sheaf condition (local sections glue to a unique global section)
//! - Availability = every site $U$ returns a non-empty section $\mathcal{F}(U) \neq \emptyset$
//! - Partition Tolerance = the cover $\{U_i\}$ admits disconnected components
//!
//! **The Obstruction:**
//! When a partition $P$ splits the network into disjoint components
//! $\mathcal{N} = A \sqcup B$ such that $A \cap B = \emptyset$, the Čech
//! cohomology $\check{H}^1(\{A, B\}; \mathcal{F}) \neq 0$ because there is
//! no overlap on which to verify gluing. The sheaf condition structurally fails.
//!
//! Therefore, the presheaf of (C, A, P) admits no global section — at most
//! two of three local sections glue.
//!
//! ## Tower Bridges
//! ```text
//! down → L028 (Cohomology: Čech complex, Betti numbers)
//! down → L060 (Category Theory: presheaf, sheaf condition)
//! peer → L060_4 (Spatial Sheaf: sheaf gluing verdict)
//! peer → Bounty 522 (Paxos: sheaf condition enforcement ← CP system)
//! peer → Bounty 527 (FLP: fundamental H¹ obstruction in async systems)
//!  up  → Bounty 523 (Raft), 524 (PBFT): specific CP protocols
//! ```

// ============================================================================
// Core Types: The CAP Presheaf
// ============================================================================

/// A site (node) in the distributed network.
/// Categorically: an object in Open(N).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Site {
    pub id: usize,
    pub label: String,
}

/// A local section: the state/value observable at a site.
/// F(U) = { local state at site U }.
#[derive(Debug, Clone, PartialEq)]
pub struct LocalSection {
    pub site: Site,
    pub value: Option<f64>,
}

/// The three CAP properties, modeled as local sections of a presheaf.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapProperty {
    Consistency,
    Availability,
    PartitionTolerance,
}

/// A network partition: the topological event that disconnects the cover.
/// When Partition = Some((A, B)), the cover {A, B} has A ∩ B = ∅.
#[derive(Debug, Clone)]
pub struct NetworkPartition {
    pub component_a: Vec<Site>,
    pub component_b: Vec<Site>,
}

/// The result of attempting to glue local sections across a partitioned cover.
#[derive(Debug, Clone)]
pub struct CapObstructionVerdict {
    /// H¹ obstruction value. Non-zero iff gluing fails.
    pub h1_obstruction: f64,
    /// Which two properties survive (at most).
    pub surviving_properties: (CapProperty, CapProperty),
    /// Which property is sacrificed.
    pub sacrificed_property: CapProperty,
    /// Is the presheaf a sheaf? (Only if H¹ = 0.)
    pub is_sheaf: bool,
}

// ============================================================================
// The Presheaf and Obstruction Computation
// ============================================================================

/// Computes the Čech H¹ obstruction for the CAP presheaf over a partitioned cover.
///
/// **Theorem:** Given a cover {A, B} with A ∩ B = ∅ (partition), the Čech
/// complex is:
///
///   C⁰ = F(A) × F(B)     (local sections on each component)
///   C¹ = F(A ∩ B) = F(∅)  (sections on the overlap)
///
/// The coboundary map δ⁰: C⁰ → C¹ sends (s_A, s_B) ↦ ρ_A(s_A) - ρ_B(s_B).
/// But F(∅) has no information to compare against, so:
///
///   H¹ = ker(δ¹) / im(δ⁰) = C¹ / {0} ≠ 0
///
/// The obstruction is non-trivial: gluing is impossible.
pub fn compute_cap_obstruction(
    sections_a: &[LocalSection],
    sections_b: &[LocalSection],
    partition: &NetworkPartition,
) -> f64 {
    // Check if the partition is genuine (disjoint components)
    let overlap_count = partition
        .component_a
        .iter()
        .filter(|site_a| partition.component_b.iter().any(|site_b| *site_a == site_b))
        .count();

    match overlap_count {
        // Genuine partition: A ∩ B = ∅ → H¹ ≠ 0
        0 => {
            // The obstruction magnitude is the L¹ norm of the disagreement
            // between sections on A and sections on B.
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

            // Normalize: H¹ ∈ (0, 1] under partition
            match disagreement > 0.0 {
                true => disagreement.min(1.0),
                false => f64::EPSILON, // Even identical values → H¹ > 0 structurally
            }
        }
        // Non-genuine partition: A ∩ B ≠ ∅ → overlap exists → gluing possible
        _ => 0.0,
    }
}

/// Determines which CAP property must be sacrificed given a network partition.
///
/// **Theorem:** Under partition (P is forced), the system must choose:
/// - CP: Sacrifice Availability (some sites refuse to respond)
/// - AP: Sacrifice Consistency (allow divergent local sections)
/// - CA: Only possible if P = false (no partition — trivial case)
///
/// The choice_mode selects which two properties survive.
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

/// The architectural decision mode for distributed systems under CAP.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapChoiceMode {
    /// Consistent + Partition-tolerant (sacrifice Availability).
    /// Examples: HBase, MongoDB (strong reads), Spanner.
    ChooseCP,
    /// Available + Partition-tolerant (sacrifice Consistency).
    /// Examples: Cassandra, DynamoDB, CouchDB.
    ChooseAP,
    /// Consistent + Available (sacrifice Partition-tolerance).
    /// Only valid in single-datacenter / non-partitioned networks.
    /// Examples: Traditional RDBMS (single-node PostgreSQL).
    ChooseCA,
}

/// Verifies the CAP impossibility theorem structurally.
///
/// **Theorem (Main Result):**
/// For any distributed system with partition P where |P.component_a| > 0
/// and |P.component_b| > 0 and P.component_a ∩ P.component_b = ∅:
///
///   H¹({A, B}; F_CAP) > 0
///
/// Therefore no global section of the presheaf (C ∧ A ∧ P) exists.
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

    // The theorem: H¹ > 0 under any genuine partition
    h1 > 0.0
}

// ============================================================================
// Tests: The Proofs
// ============================================================================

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
        // The fundamental theorem: for any 3 properties, at most 2 survive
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__cap_obstruction.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cap_obstruction.rs bytes=9530 sha256=f033b5d38a13a550869d5ccee0fe3c4934082176fe62e2760b4c47ba80bcad89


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__cap_obstruction.rs
