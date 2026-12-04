//! Statement mutations of ProbeAcquisition that must fail to compile.
//!
//! Each mutation changes one statement, definition or fixture so that a stated fact becomes
//! false. The module imports only FamilyKnowledge, so the mutants compile with plain `lean`
//! against the built library (`LEAN_PATH=.lake/build/lib/lean`). Gated like the other
//! real-Lean mutation tests.
//!
//! Ported from `tests/test_probe_acquisition_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean"],
    mutant_file: "ProbeAcquisitionMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_pair_count_off_by_one",
            source: 0,
            old: "theorem allPairs_length : ∀ n : Nat, 2 * (allPairs n).length = n * (n - 1) := by\n",
            new: "theorem allPairs_length : ∀ n : Nat, 2 * (allPairs n).length = n * (n - 1) + 1 := by\n",
        },
        Mutation {
            label: "M2_lower_bound_at_the_bound",
            source: 0,
            old: "    (hkk : k < (allPairs n).length) : ∃ p",
            new: "    (hkk : k ≤ (allPairs n).length) : ∃ p",
        },
        Mutation {
            label: "M3_exact_cost_strict_inequality_relaxed",
            source: 0,
            old: "(k : Nat), k < (allPairs n).length →",
            new: "(k : Nat), k ≤ (allPairs n).length →",
        },
        Mutation {
            label: "M4_half_square_nonstrict",
            source: 0,
            old: "    (hkk : 2 * k < n * (n - 1)) :",
            new: "    (hkk : 2 * k ≤ n * (n - 1)) :",
        },
        Mutation {
            label: "M5_merge_actor_sends_to_y",
            source: 0,
            old: "fun z => if z = y then x else z\n",
            new: "fun z => if z = y then y else z\n",
        },
        Mutation {
            label: "M7_read_table_ignores_answers",
            source: 0,
            old: "T.any (fun e => isPair e a b && e.2.2)",
            new: "T.any (fun e => isPair e a b && !e.2.2)",
        },
        Mutation {
            label: "M8_pair_match_one_order_only",
            source: 0,
            old: "(decide (e.1 = y) && decide (e.2.1 = x))\n",
            new: "false\n",
        },
        Mutation {
            label: "M9_pair_list_shifted",
            source: 0,
            old: "  | n + 1 => allPairs n ++ (List.range n).map (fun a => (a, n))\n",
            new: "  | n + 1 => allPairs n ++ (List.range n).map (fun a => (a, n + 1))\n",
        },
        Mutation {
            label: "M10_fixed_family_zero_probes",
            source: 0,
            old: "    Sharp 2 (sameT (runP probe01 (mergeAct 0 1) 1)) (mergeAct 0 1) ∧\n",
            new: "    Sharp 2 (sameT (runP probe01 (mergeAct 0 1) 0)) (mergeAct 0 1) ∧\n",
        },
        Mutation {
            label: "M11_promised_count_zero",
            source: 0,
            old: "    promisedCount 2 2 = 1 ∧\n",
            new: "    promisedCount 2 2 = 0 ∧\n",
        },
        Mutation {
            label: "M12_empty_transcript_on_one_point",
            source: 0,
            old: "theorem empty_transcript_fixes_nothing : ¬ Fixes 2 [] := by",
            new: "theorem empty_transcript_fixes_nothing : ¬ Fixes 1 [] := by",
        },
        Mutation {
            label: "M13_fixes_partition_flipped",
            source: 0,
            old: "∀ y, y < n → (p x = p y ↔ p' x = p' y)",
            new: "∀ y, y < n → (p x = p y ↔ p' x ≠ p' y)",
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
