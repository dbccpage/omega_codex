//! Statement mutations of FamilyKnowledge that must fail to compile.
//!
//! Each mutation changes a definition, a table entry, a theorem statement or a negative
//! fixture so that the statement becomes false. A mutation that still compiles means the
//! theorem did not carry the content it claims. Gated like the other real-Lean mutation
//! tests. The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! Ported from `tests/test_family_knowledge_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/WitnessedDifference/FamilyKnowledge.lean"],
    mutant_file: "FamilyKnowledgeMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_witness_single_member",
            source: 0,
            old: "theorem exceeds_three_two : Exceeds [0, 1, 2] [p1, p2] q3 := by\n",
            new: "theorem exceeds_three_two : Exceeds [0, 1, 2] [p1] q3 := by\n",
        },
        Mutation {
            label: "M2_p2_table_changed",
            source: 0,
            old: "def p2 : Nat → Nat := fun x => if x = 0 then 0 else 1\n",
            new: "def p2 : Nat → Nat := fun x => if x = 1 then 0 else 1\n",
        },
        Mutation {
            label: "M3_correspondence_not_broken",
            source: 0,
            old: "¬ Knows [0, 1, 2] [p1, fun x => p2 (swap01 x)] q3 := by\n",
            new: "¬ Knows [0, 1, 2] [p1, fun x => p2 x] q3 := by\n",
        },
        Mutation {
            label: "M4_information_count_wrong",
            source: 0,
            old: "    information [0, 1, 2, 3] [parity] = 2 ∧ ¬ Knows [0, 1, 2, 3] [parity] half := by\n",
            new: "    information [0, 1, 2, 3] [parity] = 3 ∧ ¬ Knows [0, 1, 2, 3] [parity] half := by\n",
        },
        Mutation {
            label: "M5_exceeds_iff_separation_clause",
            source: 0,
            old: "      (∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → ∃ p, p ∈ Q ∧ p x ≠ p y) ∧\n",
            new: "      (∀ x, x ∈ D → ∀ y, y ∈ D → q x = q y → ∃ p, p ∈ Q ∧ p x ≠ p y) ∧\n",
        },
        Mutation {
            label: "M6_information_decreases",
            source: 0,
            old: "    (h : ¬ Knows D Q q) : information D Q < information D (Q ++ [q]) := by\n",
            new: "    (h : ¬ Knows D Q q) : information D (Q ++ [q]) < information D Q := by\n",
        },
        Mutation {
            label: "M7_consensus_pair_separated",
            source: 0,
            old: "    ¬ SigEq [p1, p2] 0 2 ∧ SigEq [p1] 0 2 ∧\n",
            new: "    SigEq [p1, p2] 0 2 ∧ SigEq [p1] 0 2 ∧\n",
        },
        Mutation {
            label: "M8_unknown_member_count",
            source: 0,
            old: "information [0, 1, 2, 3] ([parity] ++ [half]) = 4 := by\n",
            new: "information [0, 1, 2, 3] ([parity] ++ [half]) = 3 := by\n",
        },
        Mutation {
            label: "M9_ballot_map_not_injective",
            source: 0,
            old: "ballots [fun v => 1 - v, fun v => 1 - v] [parity, half]",
            new: "ballots [fun v => 1 - v, fun _ => 2] [parity, half]",
        },
        Mutation {
            label: "M10_member_bound_raised",
            source: 0,
            old: "(h : Exceeds D Q q) (hne : Q ≠ []) : 2 ≤ Q.length := by\n",
            new: "(h : Exceeds D Q q) (hne : Q ≠ []) : 3 ≤ Q.length := by\n",
        },
        Mutation {
            label: "M11_duplicate_changes_information",
            source: 0,
            old: "information D (p :: p :: Q) = information D (p :: Q) :=\n",
            new: "information D (p :: p :: Q) = information D Q :=\n",
        },
        Mutation {
            label: "M13_class_rep_ignores_signature",
            source: 0,
            old: "  ((D.find? fun z => decide (sig Q z = sig Q x)).getD 0)\n",
            new: "  ((D.find? fun z => decide (z = x)).getD 0)\n",
        },
        Mutation {
            label: "M12_sincere_ballot_value",
            source: 0,
            old: "sincere [0, 1, 2, 3] xorPH parity x = 2 ∧ sincere [0, 1, 2, 3] xorPH half x = 2) ∧\n",
            new: "sincere [0, 1, 2, 3] xorPH parity x = 2 ∧ sincere [0, 1, 2, 3] xorPH half x = 1) ∧\n",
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
