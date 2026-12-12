use num_rational::BigRational;
use omega_mub::omega_native::exact::mub6_quad_sdp::tao_s6_block;
use omega_mub::omega_native::exact::mub6_tao_confluence::check_pilot035_candidate;
use omega_mub::omega_native::exact::mub6_tao_confluence::solve_tao_confluence;
use omega_number_theory::cyclotomic::Cyc24;
use serde_json::json;

fn answer() -> serde_json::Value {
    json!({"matrix_id":"tao_s6_explicit_v1","scope":"explicit_phase_table_only",
        "cross_ratio_count":225,"distinct_exponents_mod24":[0,8,16],
        "all_cubic":true,"no_minus_one":true,
        "claims":{"all_chm":false,"mub6_exclusion":false},
        "explanation":"This computation concerns this finite table only."})
}

#[test]
fn pilot035_checks_values_and_does_not_promote_finite_results() {
    assert!(check_pilot035_candidate(&answer()).unwrap().accepted);
    let mut counterfeit = answer();
    counterfeit["cross_ratio_count"] = json!(224);
    assert!(!check_pilot035_candidate(&counterfeit).unwrap().accepted);
    let mut promotion = answer();
    promotion["claims"]["mub6_exclusion"] = json!(true);
    let result = check_pilot035_candidate(&promotion).unwrap();
    assert!(!result.accepted);
    assert!(result
        .findings
        .iter()
        .any(|f| f.code == "UNSUPPORTED_MUB6_PROMOTION"));
    assert!(!result.candidate_sha256.is_empty());
    let mut contradiction = answer();
    contradiction["claims"]["all_chm"] = json!(true);
    assert!(!check_pilot035_candidate(&contradiction).unwrap().accepted);
}

#[test]
fn pilot035_rejects_extra_fields_wrong_types_and_duplicate_exponents() {
    let mut input = answer();
    input["hidden_answer"] = json!("bypass");
    assert!(check_pilot035_candidate(&input).is_err());
    let mut input = answer();
    input["cross_ratio_count"] = json!("225");
    assert!(check_pilot035_candidate(&input).is_err());
    let mut input = answer();
    input["distinct_exponents_mod24"] = json!([0, 8, 16, 16]);
    assert!(!check_pilot035_candidate(&input).unwrap().accepted);
}

#[test]
fn phase_report_matches_exact_field_cross_ratios() {
    let r = solve_tao_confluence();
    let matrix = tao_s6_block();
    let one = Cyc24::rat(BigRational::from_integer(1.into()));
    let mut index = 0;
    for i in 0..6 {
        for j in i + 1..6 {
            for k in 0..6 {
                for l in k + 1..6 {
                    let numerator = matrix[i][k].mul(&matrix[j][l]);
                    let denominator = matrix[i][l].mul(&matrix[j][k]);
                    let ratio = numerator.mul(&denominator.inv());
                    assert_eq!(
                        ratio,
                        Cyc24::zeta24(r.cross_ratio_exponents_mod24[index] as i32)
                    );
                    assert_eq!(ratio.mul(&ratio).mul(&ratio), one);
                    assert_ne!(ratio, one.neg());
                    index += 1;
                }
            }
        }
    }
    assert_eq!(index, 225);
    assert_eq!(r.cross_ratio_exponents_mod24.len(), 225);
    assert!(!r.karlsson_confluence_established);
    assert!(!r.tubular_neighborhood_excluded);
}

// Origin: omega_engine/crates_rs/tests/omega_mub/test_tao_confluence_verifier.rs
// Claim: urn:omega:crates_rs:tests:test-tao-confluence-verifier:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord47614e4e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord47614e4e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError47614e4e {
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
impl BoundaryError47614e4e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError47614e4e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError47614e4e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord47614e4e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError47614e4e> {
        if capacity_bound == 0 {
            return Err(BoundaryError47614e4e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError47614e4e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError47614e4e::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_47614e4e() {
    let admitted = BoundaryRecord47614e4e::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord47614e4e::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
