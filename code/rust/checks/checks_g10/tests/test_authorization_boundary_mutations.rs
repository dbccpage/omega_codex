//! Statement mutations of AuthorizationBoundary that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false or weakens a hypothesis its proof needs to `True`. A mutation that
//! still compiles means the theorem did not carry the content it claims. Gated like the other
//! real-Lean mutation tests. The module imports ZeroEquivalence, resolved through LEAN_PATH,
//! so the library build must exist first.
//!
//! Ported from `tests/test_authorization_boundary_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/Computation/AuthorizationBoundary.lean"],
    mutant_file: "AuthorizationBoundaryMutant.lean",
    lake_build: None,
    timeout: Timeout::Env { var: "OMEGA_MUTATION_TIMEOUT", default: 600 },
    mutations: &[
        Mutation {
            label: "M1_adequacy_drops_same_report",
            source: 0,
            old: "  ∀ left right, report left = report right → valid left = valid right",
            new: "  ∀ left right, valid left = valid right",
        },
        Mutation {
            label: "M2_acceptance_complete_weakens_rejection_sound",
            source: 0,
            old: "    (rejectionSound : RejectionSound valid terminalize)\n    (closed : TerminalClosed terminalize) :\n    AcceptanceComplete valid terminalize := by",
            new: "    (rejectionSound : True)\n    (closed : TerminalClosed terminalize) :\n    AcceptanceComplete valid terminalize := by",
        },
        Mutation {
            label: "M3_closed_theorem_weakens_closed",
            source: 0,
            old: "    (closed : TerminalClosed terminalize) : False := by\n  exact no_total_decider_blocks_sound_complete_authorization",
            new: "    (closed : True) : False := by\n  exact no_total_decider_blocks_sound_complete_authorization",
        },
        Mutation {
            label: "M4_acceptance_bit_reads_not_rejected",
            source: 0,
            old: "  fun proposal => terminalize proposal == .authorized",
            new: "  fun proposal => terminalize proposal != .rejected",
        },
        Mutation {
            label: "M5_bool_fixture_leaves_false_open",
            source: 0,
            old: "  | true => .authorized\n  | false => .rejected",
            new: "  | true => .authorized\n  | false => .unresolved",
        },
        Mutation {
            label: "M6_needs_acceptance_sound_wrong_witness",
            source: 0,
            old: "    let t : Bool → AuthorizationTerminal := fun _ => .authorized",
            new: "    let t : Bool → AuthorizationTerminal := fun _ => .rejected",
        },
        Mutation {
            label: "M7_separated_collapsed_constant_validity",
            source: 0,
            old: "  report := fun _ => ()\n  valid := fun bit => bit",
            new: "  report := fun _ => ()\n  valid := fun _ => true",
        },
        Mutation {
            label: "M8_site_independence_changes_validity",
            source: 0,
            old: "        source evaluator presentation.report presentation.valid) :=",
            new: "        source evaluator presentation.report (fun _ => true)) :=",
        },
        Mutation {
            label: "M9_rejecting_extension_accepts",
            source: 0,
            old: "  valid := fun value => !value\n  terminal := fun _ => false",
            new: "  valid := fun value => !value\n  terminal := fun _ => true",
        },
        Mutation {
            label: "M10_quotient_iff_drops_zeroRel",
            source: 0,
            old: "      (∀ left right : α, ZeroRel K left right → valid left = valid right) :=\n  ⟨fun",
            new: "      (∀ left right : α, valid left = valid right) :=\n  ⟨fun",
        },
        Mutation {
            label: "M11_identity_report_wrong_decision",
            source: 0,
            old: "    FactorsThrough (fun proposal : Proposal => proposal) valid valid := by",
            new: "    FactorsThrough (fun proposal : Proposal => proposal) valid (fun _ => true) := by",
        },
        Mutation {
            label: "M12_converse_weakens_decides",
            source: 0,
            old: "    (decides : Decides valid (acceptanceBit terminalize)) :\n    AcceptanceSound",
            new: "    (decides : True) :\n    AcceptanceSound",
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
