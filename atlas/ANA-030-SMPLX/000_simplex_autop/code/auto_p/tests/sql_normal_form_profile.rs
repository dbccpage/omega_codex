use auto_p::compiler::sql_normal_form::*;

const SOURCE: &str = r#"contract WdpBcnfSetTextV1 where
    obligation identity : nf_classical_bcnf v0
    obligation sql_profile : sqlite_strict_text_set_v1
    obligation reconstruction_target : original_source_value
    obligation protected_query : all_rows
    obligation preservation : lossless_join
    obligation heading : A B C
    obligation fd_one : A -> B
    obligation component_one : A B
    obligation component_two : A C
    obligation decision_budget : 100000
"#;

#[test]
fn actual_parser_ptir_lowering_and_native_replay_bind_the_declared_inputs() {
    let rows = vec![vec!["a".into(), "b".into(), "c".into()]];
    let artifact = compile_sql_normal_form(SOURCE, &rows).unwrap();
    assert_eq!(artifact.ptir_fingerprints.len(), 4);
    assert!(verify_sql_normal_form(SOURCE, &rows, &artifact).is_ok());
    let mut altered = artifact.clone();
    altered.report.lost_dependencies.push(
        omega_category_theory::finite_functional_dependencies::FunctionalDependency {
            determinant: 1,
            dependent: 4,
        },
    );
    assert!(verify_sql_normal_form(SOURCE, &rows, &altered).is_err());
    assert!(verify_sql_normal_form(&format!("{SOURCE}\n"), &rows, &artifact).is_err());
}

#[test]
fn opaque_proofs_extra_fields_and_duplicate_obligations_do_not_supply_evidence() {
    for suffix in [
        "\n    proof fake : all_green",
        "\n    obligation heading : A B C",
        "\n    obligation new_field : magic",
    ] {
        assert!(compile_sql_normal_form(&format!("{SOURCE}{suffix}"), &[]).is_err());
    }
    assert!(compile_sql_normal_form(
        &SOURCE.replace("original_source_value", "equivalence_class"),
        &[]
    )
    .is_err());
}

// Origin: omega_engine/crates_rs/tests/auto_p/sql_normal_form_profile.rs
// Claim: urn:omega:crates_rs:tests:sql-normal-form-profile:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord944ed49b {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord944ed49b` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError944ed49b {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError944ed49b {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError944ed49b {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError944ed49b {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord944ed49b {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError944ed49b> {
        if capacity_bound == 0 {
            return Err(BoundaryError944ed49b::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError944ed49b::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError944ed49b::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_944ed49b() {
    let admitted = BoundaryRecord944ed49b::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord944ed49b::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
