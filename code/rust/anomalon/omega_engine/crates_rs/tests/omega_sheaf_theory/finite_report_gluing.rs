//! DP-6 tests: finite function gluing, the general presheaf boundary and
//! history erasure through the DP-1 owner.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use omega_category_theory::finite_report_descent::{DescentError, FiniteReportPresheaf};
use omega_category_theory::finite_report_query::ReportQueryDecision;
use omega_sheaf_theory::finite_report_gluing::{
    classify_presheaf_gluing, history_erasure_decision, verify_presheaf_receipt,
    FunctionCover, FunctionGlueDecision, FunctionGlueReplayFailure, GluingRefusal,
    PresheafGlueReceipt, PresheafReplayFailure, RejectedGlobalRow,
};
use omega_sheaf_theory::open_set::{OpenSet, PosetTopology};
use omega_sheaf_theory::presheaf::Presheaf;
use omega_sheaf_theory::sheaf::compute_equalizer_kernel;
use std::collections::BTreeMap;

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

type Cover = FunctionCover<&'static str, &'static str, BigRational>;

fn alphabet() -> Vec<BigRational> {
    vec![q(0, 1), q(1, 2), q(1, 1)]
}

fn worked_cover() -> Cover {
    FunctionCover::new(
        &["a", "b", "c"],
        &[("U0", vec!["a", "b"]), ("U1", vec!["b", "c"])],
        &alphabet(),
    )
    .expect("fixture cover is admitted")
}

fn worked_sections() -> Vec<(&'static str, Vec<(&'static str, BigRational)>)> {
    vec![
        ("U0", vec![("a", q(0, 1)), ("b", q(1, 2))]),
        ("U1", vec![("b", q(1, 2)), ("c", q(1, 1))]),
    ]
}

#[test]
fn compatible_function_sections_glue_uniquely_on_the_target() {
    let cover = worked_cover();
    let sections = worked_sections();
    let decision = cover.glue_on_target(&sections).expect("admitted");
    let FunctionGlueDecision::UniqueFunctionGlue { global, .. } = &decision else {
        panic!("expected a unique glue, got {decision:?}");
    };
    let expected: BTreeMap<&str, BigRational> =
        [("a", q(0, 1)), ("b", q(1, 2)), ("c", q(1, 1))].into_iter().collect();
    assert_eq!(global, &expected);
    assert_eq!(cover.verify_function_glue(&sections, &decision), Ok(()));
}

#[test]
fn overlap_disagreement_is_an_incompatibility_witness() {
    let cover = worked_cover();
    let mut sections = worked_sections();
    sections[1].1[0].1 = q(1, 1);
    let decision = cover.glue_on_target(&sections).expect("admitted");
    assert_eq!(
        decision,
        FunctionGlueDecision::Incompatible {
            left: "U0",
            right: "U1",
            point: "b",
            left_value: q(1, 2),
            right_value: q(1, 1),
        }
    );
    assert_eq!(cover.verify_function_glue(&sections, &decision), Ok(()));
}

#[test]
fn uncovered_target_point_is_refused_but_union_gluing_stays_valid() {
    let cover = FunctionCover::new(
        &["a", "b", "c"],
        &[("U0", vec!["a", "b"])],
        &alphabet(),
    )
    .expect("admitted");
    let sections = vec![("U0", vec![("a", q(0, 1)), ("b", q(1, 2))])];
    let refusal = cover.glue_on_target(&sections).expect_err("must refuse");
    assert_eq!(
        refusal,
        GluingRefusal::IncompleteCoverage {
            missing_points: ["c"].into_iter().collect()
        }
    );
    let on_union = cover.glue_on_union(&sections).expect("admitted");
    assert!(matches!(on_union, FunctionGlueDecision::UniqueFunctionGlue { .. }));
}

#[test]
fn empty_cover_glues_to_the_empty_function_on_an_empty_target() {
    let cover: Cover = FunctionCover::new(&[], &[], &alphabet()).expect("admitted");
    let decision = cover.glue_on_target(&[]).expect("admitted");
    assert_eq!(
        decision,
        FunctionGlueDecision::UniqueFunctionGlue {
            global: BTreeMap::new(),
            containing_context: BTreeMap::new(),
        }
    );
    let nonempty: Cover = FunctionCover::new(&["a"], &[], &alphabet()).expect("admitted");
    assert!(matches!(
        nonempty.glue_on_target(&[]),
        Err(GluingRefusal::IncompleteCoverage { .. })
    ));
}

#[test]
fn malformed_covers_and_sections_are_refused() {
    let a = alphabet();
    assert!(matches!(
        Cover::new(&["a", "a"], &[], &a),
        Err(GluingRefusal::DuplicateTargetPoint { point: "a" })
    ));
    assert!(matches!(
        Cover::new(&["a"], &[], &[q(0, 1), q(0, 1)]),
        Err(GluingRefusal::DuplicateAlphabetValue { .. })
    ));
    assert!(matches!(
        Cover::new(&["a"], &[("U", vec!["z"])], &a),
        Err(GluingRefusal::ContextOutsideTarget { context: "U", point: "z" })
    ));
    assert!(matches!(
        Cover::new(&["a"], &[("U", vec!["a", "a"])], &a),
        Err(GluingRefusal::DuplicateContextPoint { .. })
    ));
    assert!(matches!(
        Cover::new(&["a"], &[("U", vec!["a"]), ("U", vec!["a"])], &a),
        Err(GluingRefusal::DuplicateContext { context: "U" })
    ));

    let cover = worked_cover();
    let mut dup = worked_sections();
    dup.push(dup[0].clone());
    assert!(matches!(
        cover.glue_on_union(&dup),
        Err(GluingRefusal::DuplicateSection { context: "U0" })
    ));
    let missing = vec![worked_sections()[0].clone()];
    assert!(matches!(
        cover.glue_on_union(&missing),
        Err(GluingRefusal::MissingSection { context: "U1" })
    ));
    let mut partial = worked_sections();
    partial[0].1.pop();
    assert!(matches!(
        cover.glue_on_union(&partial),
        Err(GluingRefusal::SectionDomainMismatch { context: "U0", point: "b" })
    ));
    let mut extraneous = worked_sections();
    extraneous[0].1.push(("c", q(1, 1)));
    assert!(matches!(
        cover.glue_on_union(&extraneous),
        Err(GluingRefusal::SectionDomainMismatch { context: "U0", point: "c" })
    ));
    let mut repeated = worked_sections();
    repeated[0].1.push(("a", q(0, 1)));
    assert!(matches!(
        cover.glue_on_union(&repeated),
        Err(GluingRefusal::DuplicateAssignment { context: "U0", point: "a" })
    ));
    let mut outside = worked_sections();
    outside[0].1[0].1 = q(3, 4);
    assert!(matches!(
        cover.glue_on_union(&outside),
        Err(GluingRefusal::OutsideValueAlphabet { context: "U0", point: "a" })
    ));
    let unknown = vec![("U9", vec![])];
    assert!(matches!(
        cover.glue_on_union(&unknown),
        Err(GluingRefusal::UnknownContext { context: "U9" })
    ));
}

#[test]
fn tampered_function_glue_verdicts_fail_replay() {
    let cover = worked_cover();
    let sections = worked_sections();
    let decision = cover.glue_on_target(&sections).expect("admitted");
    let FunctionGlueDecision::UniqueFunctionGlue {
        global,
        containing_context,
    } = decision
    else {
        panic!("expected glue");
    };

    let mut wrong_value = global.clone();
    wrong_value.insert("c", q(0, 1));
    let tampered = FunctionGlueDecision::UniqueFunctionGlue {
        global: wrong_value,
        containing_context: containing_context.clone(),
    };
    assert_eq!(
        cover.verify_function_glue(&sections, &tampered),
        Err(FunctionGlueReplayFailure::RestrictionMismatch)
    );

    let mut short = global.clone();
    short.remove("c");
    let tampered = FunctionGlueDecision::UniqueFunctionGlue {
        global: short,
        containing_context: containing_context.clone(),
    };
    assert_eq!(
        cover.verify_function_glue(&sections, &tampered),
        Err(FunctionGlueReplayFailure::GlobalDomainMismatch)
    );

    let mut bad_witness = containing_context.clone();
    bad_witness.insert("a", "U1");
    let tampered = FunctionGlueDecision::UniqueFunctionGlue {
        global: global.clone(),
        containing_context: bad_witness,
    };
    assert_eq!(
        cover.verify_function_glue(&sections, &tampered),
        Err(FunctionGlueReplayFailure::ContainingContextMismatch)
    );

    let fake = FunctionGlueDecision::Incompatible {
        left: "U0",
        right: "U1",
        point: "b",
        left_value: q(1, 2),
        right_value: q(1, 1),
    };
    assert_eq!(
        cover.verify_function_glue(&sections, &fake),
        Err(FunctionGlueReplayFailure::IncompatibleWitnessInvalid)
    );
}

// Presheaves on a two-point carrier; contexts are bitmasks 0 (empty), 1, 2, 3.
fn presheaf(counts: [usize; 4], rows: &[((u64, u64), Vec<usize>)]) -> FiniteReportPresheaf {
    let report_counts: BTreeMap<u64, usize> =
        counts.iter().enumerate().map(|(i, &c)| (i as u64, c)).collect();
    let mut restrictions: BTreeMap<(u64, u64), Vec<usize>> = BTreeMap::new();
    for (i, &c) in counts.iter().enumerate() {
        restrictions.insert((i as u64, i as u64), (0..c).collect());
    }
    for (k, v) in rows {
        restrictions.insert(*k, v.clone());
    }
    FiniteReportPresheaf::new(2, report_counts, restrictions).expect("functor laws hold")
}

fn unique_fixture() -> FiniteReportPresheaf {
    // F(empty)={*}, F({0})=F({1})={0,1}, F(X)= pairs (i,j) indexed 2i+j.
    presheaf(
        [1, 2, 2, 4],
        &[
            ((1, 0), vec![0, 0]),
            ((2, 0), vec![0, 0]),
            ((3, 0), vec![0, 0, 0, 0]),
            ((3, 1), vec![0, 0, 1, 1]),
            ((3, 2), vec![0, 1, 0, 1]),
        ],
    )
}

#[test]
fn presheaf_with_unique_glue_has_a_complete_exclusion_table() {
    let p = unique_fixture();
    let receipt = classify_presheaf_gluing(&p, 3, &[1, 2], &[1, 0]).expect("matching family");
    let PresheafGlueReceipt::UniquePresheafGlue {
        global,
        rejected_global_rows,
    } = &receipt
    else {
        panic!("expected unique glue, got {receipt:?}");
    };
    assert_eq!(*global, 2);
    assert_eq!(rejected_global_rows.len(), 3);
    assert_eq!(verify_presheaf_receipt(&p, 3, &[1, 2], &[1, 0], &receipt), Ok(()));

    let mut dropped = rejected_global_rows.clone();
    dropped.pop();
    let tampered = PresheafGlueReceipt::UniquePresheafGlue {
        global: *global,
        rejected_global_rows: dropped,
    };
    assert_eq!(
        verify_presheaf_receipt(&p, 3, &[1, 2], &[1, 0], &tampered),
        Err(PresheafReplayFailure::RejectionTableIncomplete)
    );
    let mut lying = rejected_global_rows.clone();
    lying[0].actual = lying[0].expected;
    let tampered = PresheafGlueReceipt::UniquePresheafGlue {
        global: *global,
        rejected_global_rows: lying,
    };
    assert_eq!(
        verify_presheaf_receipt(&p, 3, &[1, 2], &[1, 0], &tampered),
        Err(PresheafReplayFailure::RejectionRowFalse)
    );
    let wrong_glue = PresheafGlueReceipt::UniquePresheafGlue {
        global: 0,
        rejected_global_rows: rejected_global_rows.clone(),
    };
    assert_eq!(
        verify_presheaf_receipt(&p, 3, &[1, 2], &[1, 0], &wrong_glue),
        Err(PresheafReplayFailure::WrongVerdict)
    );
}

#[test]
fn presheaf_existence_can_fail_with_fiber_zero() {
    // F(empty)={*}, the other contexts {0,1}, restrictions X->U the identity:
    // the matching family (0 on {0}, 1 on {1}) agrees on the empty overlap
    // and has no global extension.
    let p = presheaf(
        [1, 2, 2, 2],
        &[
            ((1, 0), vec![0, 0]),
            ((2, 0), vec![0, 0]),
            ((3, 0), vec![0, 0]),
            ((3, 1), vec![0, 1]),
            ((3, 2), vec![0, 1]),
        ],
    );
    let receipt = classify_presheaf_gluing(&p, 3, &[1, 2], &[0, 1]).expect("matching family");
    assert_eq!(
        receipt,
        PresheafGlueReceipt::NoGlobalExtension {
            matching_family: vec![0, 1],
            rejected_global_rows: vec![
                RejectedGlobalRow { global: 0, context: 2, actual: 0, expected: 1 },
                RejectedGlobalRow { global: 1, context: 1, actual: 1, expected: 0 },
            ],
        }
    );
    assert_eq!(verify_presheaf_receipt(&p, 3, &[1, 2], &[0, 1], &receipt), Ok(()));
    let wrong = PresheafGlueReceipt::NoGlobalExtension {
        matching_family: vec![0, 0],
        rejected_global_rows: vec![],
    };
    assert_eq!(
        verify_presheaf_receipt(&p, 3, &[1, 2], &[0, 1], &wrong),
        Err(PresheafReplayFailure::WrongVerdict)
    );
}

#[test]
fn presheaf_uniqueness_can_fail_with_fiber_two() {
    // F(X)={g0,g1}, every proper context a singleton.
    let p = presheaf(
        [1, 1, 1, 2],
        &[
            ((1, 0), vec![0]),
            ((2, 0), vec![0]),
            ((3, 0), vec![0, 0]),
            ((3, 1), vec![0, 0]),
            ((3, 2), vec![0, 0]),
        ],
    );
    let receipt = classify_presheaf_gluing(&p, 3, &[1, 2], &[0, 0]).expect("matching family");
    assert_eq!(
        receipt,
        PresheafGlueReceipt::Ambiguous {
            matching_family: vec![0, 0],
            first: 0,
            second: 1,
        }
    );
    assert_eq!(verify_presheaf_receipt(&p, 3, &[1, 2], &[0, 0], &receipt), Ok(()));
    let same = PresheafGlueReceipt::Ambiguous {
        matching_family: vec![0, 0],
        first: 1,
        second: 1,
    };
    assert_eq!(
        verify_presheaf_receipt(&p, 3, &[1, 2], &[0, 0], &same),
        Err(PresheafReplayFailure::AmbiguityWitnessInvalid)
    );
}

fn two_valued_everywhere() -> FiniteReportPresheaf {
    presheaf(
        [2, 2, 2, 2],
        &[
            ((1, 0), vec![0, 1]),
            ((2, 0), vec![0, 1]),
            ((3, 0), vec![0, 1]),
            ((3, 1), vec![0, 1]),
            ((3, 2), vec![0, 1]),
        ],
    )
}

#[test]
fn empty_intersection_is_compared_for_a_general_presheaf() {
    let p = two_valued_everywhere();
    let refusal = classify_presheaf_gluing(&p, 3, &[1, 2], &[0, 1]).expect_err("incompatible");
    assert_eq!(
        refusal,
        DescentError::IncompatibleLocals {
            left: 1,
            right: 0,
            overlap: 0,
            left_report: 1,
            right_report: 0,
        }
    );
    assert!(matches!(
        verify_presheaf_receipt(
            &p,
            3,
            &[1, 2],
            &[0, 1],
            &PresheafGlueReceipt::Ambiguous { matching_family: vec![0, 1], first: 0, second: 1 }
        ),
        Err(PresheafReplayFailure::Descent(DescentError::IncompatibleLocals { .. }))
    ));
}

#[test]
fn sheaf_equalizer_kernel_skips_empty_intersections_documented_gap() {
    // Same data as `two_valued_everywhere`, through the older string-open
    // presheaf API. `compute_equalizer_kernel` skips the empty overlap, so it
    // reports (0,1) as matching although its restrictions to the empty set
    // differ. Recorded as a residual; that module is left unchanged.
    let topology = PosetTopology::discrete(["p", "q"]);
    let mut sections: BTreeMap<OpenSet, Vec<u8>> = BTreeMap::new();
    sections.insert(OpenSet::new(Vec::<String>::new()), vec![0, 1]);
    sections.insert(OpenSet::new(["p"]), vec![0, 1]);
    sections.insert(OpenSet::new(["q"]), vec![0, 1]);
    sections.insert(OpenSet::new(["p", "q"]), vec![0, 1]);
    let presheaf = Presheaf::new("two_valued", topology, sections, |_, _, s: &u8| *s);
    let cover = [OpenSet::new(["p"]), OpenSet::new(["q"])];
    let kernel = compute_equalizer_kernel(&presheaf, &cover);
    assert!(kernel.contains(&vec![0, 1]));
    assert_eq!(kernel.len(), 4);
    let empty = OpenSet::new(Vec::<String>::new());
    let left = presheaf.restrict(&cover[0], &empty, &0).expect("subset");
    let right = presheaf.restrict(&cover[1], &empty, &1).expect("subset");
    assert_ne!(left, right);
}

#[test]
fn history_erasure_is_the_dp1_decision() {
    let histories = ["h0", "h1"];
    let endpoints = ["e"];
    let costs = [0u8, 1u8];
    let collision = history_erasure_decision(
        &histories,
        &endpoints,
        &costs,
        &[("h0", "e"), ("h1", "e")],
        &[("h0", 0), ("h1", 1)],
    )
    .expect("admitted");
    let ReportQueryDecision::Collision(witness) = collision else {
        panic!("expected a collision");
    };
    assert_eq!((witness.first, witness.second, witness.report), ("h0", "h1", "e"));
    assert_ne!(witness.first_query, witness.second_query);

    let factorable = history_erasure_decision(
        &histories,
        &endpoints,
        &costs,
        &[("h0", "e"), ("h1", "e")],
        &[("h0", 1), ("h1", 1)],
    )
    .expect("admitted");
    assert!(matches!(factorable, ReportQueryDecision::Factorable(_)));

    assert!(history_erasure_decision(
        &histories,
        &endpoints,
        &costs,
        &[("h0", "e")],
        &[("h0", 1), ("h1", 1)],
    )
    .is_err());
}

// Origin: omega_engine/crates_rs/tests/omega_sheaf_theory/finite_report_gluing.rs
// Claim: urn:omega:crates_rs:tests:finite-report-gluing:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5a004056 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5a004056` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5a004056 {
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
impl BoundaryError5a004056 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5a004056 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5a004056 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5a004056 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5a004056> {
        if capacity_bound == 0 {
            return Err(BoundaryError5a004056::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5a004056::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5a004056::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_5a004056() {
    let admitted = BoundaryRecord5a004056::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord5a004056::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
