//! Statement mutations of ActionSufficiency that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports WitnessedDifference.ProposalAdmissionBridge, so the library must
//! be built (LEAN_PATH points at .lake/build/lib/lean) before the mutants are compiled.
//!
//! Ported from `tests/test_action_sufficiency_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/ActionSufficiency.lean"],
    mutant_file: "ActionSufficiencyMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_act_min_zero",
            source: 0,
            old: "solvesAct t ∧ worst t = 1)",
            new: "solvesAct t ∧ worst t = 0)",
        },
        Mutation {
            label: "M2_identify_min_ten",
            source: 0,
            old: "solvesId t ∧ worst t = 11)",
            new: "solvesId t ∧ worst t = 10)",
        },
        Mutation {
            label: "M3_price_t2_one",
            source: 0,
            old: "  | .t2 => 10\n",
            new: "  | .t2 => 1\n",
        },
        Mutation {
            label: "M4_helly_m3_loses_c",
            source: 0,
            old: "  | .m3, .c => true\n",
            new: "  | .m3, .c => false\n",
        },
        Mutation {
            label: "M5_t1_outcome_m1_flipped",
            source: 0,
            old: "  | .t1, .m1 => false\n",
            new: "  | .t1, .m1 => true\n",
        },
        Mutation {
            label: "M6_iff_drops_listed_policy",
            source: 0,
            old: "(∃ pi : D → Act, (∀ d, pi d ∈ dflt :: acts) ∧\n",
            new: "(∃ pi : D → Act,\n",
        },
        Mutation {
            label: "M7_complete_drops_hypothesis",
            source: 0,
            old: "(acts : List Act) (dflt : Act) (hcomplete : ∀ a, a ∈ acts) :",
            new: "(acts : List Act) (dflt : Act) :",
        },
        Mutation {
            label: "M8_query_drops_full_listing",
            source: 0,
            old: "(ps : List P) (hall : ∀ p, p ∈ ps) (Q : P → D)",
            new: "(ps : List P) (Q : P → D)",
        },
        Mutation {
            label: "M9_class_list_drops_stop",
            source: 0,
            old: "  [.stop] ++\n",
            new: "  [] ++\n",
        },
        Mutation {
            label: "M10_nr_allows_repeats",
            source: 0,
            old: "!(used.contains t) &&",
            new: "true &&",
        },
        Mutation {
            label: "M11_fiber_test_negated",
            source: 0,
            old: "ps.all (fun p => !(decide (Q p = d)) || allowed p a)",
            new: "ps.all (fun p => (decide (Q p = d)) || allowed p a)",
        },
        Mutation {
            label: "M12_t2_alone_cost_one",
            source: 0,
            old: "worst (.run .t2 .stop .stop) = 10",
            new: "worst (.run .t2 .stop .stop) = 1",
        },
        Mutation {
            label: "M13_empty_countermodel_inhabited",
            source: 0,
            old: "¬ Nonempty (Unit → Empty)",
            new: "¬ Nonempty (Unit → Unit)",
        },
        Mutation {
            label: "M14_cost_uses_min",
            source: 0,
            old: "max (costOf m t) acc",
            new: "min (costOf m t) acc",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
