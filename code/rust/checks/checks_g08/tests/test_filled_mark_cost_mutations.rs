//! Statement mutations of FilledMarkCost that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition, one constructor guard or one
//! fixture so that a stated fact becomes false (a wrong cost, a dropped or swapped clause of a
//! criterion, a changed carry rule). A mutation that still compiles means the module did not carry
//! the content it claims. Gated like the other real-Lean mutation tests. The module imports
//! GaugeCostDistance, so the mutants compile with plain `lean` against the built library
//! (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/WitnessedDifference/FilledMarkCost.lean";
const STEM: &str = "FilledMarkCost";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M01_fcost_eq_plus_one",
        concat!(
            "(hwf : P.st.WF) {c : Nat} (hcc : Cost3 P.st c) :\n",
            "    FCost P (c + P.fc) := by\n",
            "  let P' : FSt",
        ),
        concat!(
            "(hwf : P.st.WF) {c : Nat} (hcc : Cost3 P.st c) :\n",
            "    FCost P (c + P.fc + 1) := by\n",
            "  let P' : FSt",
        ),
    ),
    (
        "M02_tcost_eq_plus_one",
        concat!(
            "theorem tcost_eq {P : TSt} (hwf : P.WF) {c : Nat} (hcc : Cost3 P.st c) :\n",
            "    TCost P (c + P.T.length) := by",
        ),
        concat!(
            "theorem tcost_eq {P : TSt} (hwf : P.WF) {c : Nat} (hcc : Cost3 P.st c) :\n",
            "    TCost P (c + P.T.length + 1) := by",
        ),
    ),
    (
        "M03_identify_two_filled_wrong_cost",
        "FCost pairFilled 4 ∧ FCost pairIdentified 2 := by",
        "FCost pairFilled 4 ∧ FCost pairIdentified 3 := by",
    ),
    (
        "M04_parity_fails_wrong_cost",
        "TCost triFilled 4 ∧ TCost ⟨⟨2, []⟩, []⟩ 2 := by",
        "TCost triFilled 4 ∧ TCost ⟨⟨2, []⟩, []⟩ 4 := by",
    ),
    (
        "M05_filled_reach_clause_dropped",
        "FReachR P Q ↔ (0 < Q.st.n ∨ P.st.n = 0) ∧ (Q.HasFilled ∨ ¬ P.HasFilled) := by",
        "FReachR P Q ↔ (0 < Q.st.n ∨ P.st.n = 0) ∧ (¬ Q.HasFilled ∨ ¬ P.HasFilled) := by",
    ),
    (
        "M06_triple_reach_needs_empty_source",
        "    TReachR P Q ↔ 0 < Q.st.n ∨ P.st.n = 0 := by",
        "    TReachR P Q ↔ 0 < Q.st.n := by",
    ),
    (
        "M07_told_loop_zero",
        "∃ x, x < P.st.n ∧ P.fl x = true ∧ excess P.st x x ≠ 0",
        "∃ x, x < P.st.n ∧ P.fl x = true ∧ excess P.st x x = 0",
    ),
    (
        "M08_not_told_cases_nothing_hyp_dropped",
        concat!(
            "(hnn : ¬ Same3 P.st ⟨P.st.n, []⟩) (ht : ¬ Told P) :\n",
            "    ThreeKinds P := by",
        ),
        concat!(
            "(hnn : True) (ht : ¬ Told P) :\n",
            "    ThreeKinds P := by",
        ),
    ),
    (
        "M09_i2_witness_flipped",
        "idF 2 0 1 oneFilled.fl 0 = true ∧ ∀ w",
        "idF 2 0 1 oneFilled.fl 0 = false ∧ ∀ w",
    ),
    (
        "M10_criterion_fails_swapped",
        "(0 < Q.st.n ∨ P.st.n = 0) ∧ P.HasFilled ∧ ¬ Q.HasFilled := by",
        "(0 < Q.st.n ∨ P.st.n = 0) ∧ ¬ P.HasFilled ∧ Q.HasFilled := by",
    ),
    ("M11_fill_cost_no_rise", "FCost (P.fill x) (c + P.fc + 1) := by", "FCost (P.fill x) (c + P.fc) := by"),
    (
        "M12_empty_result_returned_to",
        concat!(
            "    ¬ TReachR P (tbare empty) := by\n",
            "  intro h",
        ),
        concat!(
            "    TReachR P (tbare empty) := by\n",
            "  intro h",
        ),
    ),
    (
        "M13_dedup_drops_triples",
        "  | t :: l => if t ∈ l then dedup l else t :: dedup l",
        "  | t :: l => if t ∈ l then dedup l else dedup l",
    ),
    (
        "M14_told_fixture_without_loop",
        "def toldOne : FSt := ⟨⟨1, [⟨.r, 0, 0⟩]⟩, fun x => decide (x = 0)⟩",
        "def toldOne : FSt := ⟨⟨1, []⟩, fun x => decide (x = 0)⟩",
    ),
    (
        "M15_fill_does_not_mark",
        "def FSt.fill (P : FSt) (x : Nat) : FSt := ⟨P.st, fun y => decide (y = x) || P.fl y⟩",
        "def FSt.fill (P : FSt) (x : Nat) : FSt := ⟨P.st, fun y => P.fl y⟩",
    ),
    (
        "M16_arc_fixture_two_way_nonzero",
        "def arcThree : St := ⟨3, [⟨.r, 0, 1⟩, ⟨.s, 1, 0⟩]⟩",
        "def arcThree : St := ⟨3, [⟨.r, 0, 1⟩, ⟨.s, 1, 2⟩]⟩",
    ),
    (
        "M17_idF_or_instead_of_and",
        "(List.range n).any (fun w' => F w' && decide (glue n u v w' = w))",
        "(List.range n).any (fun w' => F w' || decide (glue n u v w' = w))",
    ),
    (
        "M18_carry_keeps_degenerate",
        concat!(
            "(t.map (glue n u v)).Distinct then some (t.map (glue n u v)).norm\n",
            "    else none))",
        ),
        concat!(
            "(t.map (glue n u v)).Distinct then some (t.map (glue n u v)).norm\n",
            "    else some (t.map (glue n u v)).norm))",
        ),
    ),
    (
        "M19_fcount_double",
        "| m + 1 => fcount F m + (if F m = true then 1 else 0)",
        "| m + 1 => fcount F m + (if F m = true then 2 else 0)",
    ),
    (
        "M20_never_told_reversed",
        concat!(
            "    (F : Nat → Bool) : ¬ Told ⟨G, F⟩ := by\n",
            "  rintro",
        ),
        concat!(
            "    (F : Nat → Bool) : Told ⟨G, F⟩ := by\n",
            "  rintro",
        ),
    ),
    (
        "M21_told_not_nothing_reversed",
        "(h : Told P) : ¬ Same3 P.st ⟨P.st.n, []⟩ := by",
        "(h : Told P) : Same3 P.st ⟨P.st.n, []⟩ := by",
    ),
    (
        "M22_filled_persists_reversed",
        concat!(
            "(h : FReach P Q k) (hfl : P.HasFilled) :\n",
            "    Q.HasFilled := by",
        ),
        concat!(
            "(h : FReach P Q k) (hfl : Q.HasFilled) :\n",
            "    P.HasFilled := by",
        ),
    ),
    (
        "M23_oneFilled_reaches_unfilled",
        "    ReachR oneFilled.st (bare ⟨1, []⟩).st ∧ ¬ FReachR oneFilled (bare ⟨1, []⟩) := by",
        "    ReachR oneFilled.st (bare ⟨1, []⟩).st ∧ FReachR oneFilled (bare ⟨1, []⟩) := by",
    ),
    (
        "M24_kind_one_filled_loop",
        "(∃ x, x < P.st.n ∧ P.fl x = false ∧ excess P.st x x ≠ 0 ∧ Told (P.fill x)) ∨",
        "(∃ x, x < P.st.n ∧ P.fl x = true ∧ excess P.st x x ≠ 0 ∧ Told (P.fill x)) ∨",
    ),
    (
        "M26_fcost_eq_value_lowered",
        concat!(
            "(hwf : P.st.WF) {c : Nat} (hcc : Cost3 P.st c) :\n",
            "    FCost P (c + P.fc) := by\n",
            "  let P' : FSt",
        ),
        concat!(
            "(hwf : P.st.WF) {c : Nat} (hcc : Cost3 P.st c) :\n",
            "    FCost P (c + P.fc - 1) := by\n",
            "  let P' : FSt",
        ),
    ),
    (
        "M27_bad_start_marks_not_stray",
        "def badStart : FSt := ⟨empty, fun x => decide (x = 0)⟩",
        "def badStart : FSt := ⟨empty, fun x => decide (x = 5)⟩",
    ),
    (
        "M28_triple_fixture_distinct_claim",
        "((Tri.Distinct ⟨0, 1, 5⟩ ∧ Tri.Least ⟨0, 1, 5⟩) ∧ ¬ TCost ⟨⟨3, []⟩, [⟨0, 1, 5⟩]⟩ c)",
        "((Tri.Distinct ⟨0, 1, 5⟩ ∧ Tri.Least ⟨0, 1, 5⟩) ∧ ¬ TCost ⟨⟨6, []⟩, [⟨0, 1, 5⟩]⟩ c)",
    ),
    (
        "M25_triple_vanishes_to_no_terms",
        "theorem triple_vanishes : TReachR triFilled (tbare ⟨3, []⟩) :=",
        "theorem triple_vanishes : TReachR triFilled (tbare ⟨0, []⟩) :=",
    ),
];

fn cfg() -> lm::Config {
    lm::Config::lean(SOURCE, STEM)
}

/// Needs no compiler: every mutation site is present exactly once in the unmutated source.
#[test]
fn mutation_sites_occur_exactly_once() {
    let sites: Vec<(&str, &str)> = MUTATIONS.iter().map(|m| (m.0, m.1)).collect();
    lm::assert_sites_unique(SOURCE, &sites);
}

#[test]
fn test_original_compiles() {
    if lm::enabled() {
        lm::assert_original_compiles(&cfg());
    }
}

#[test]
fn test_mutations_fail_to_compile() {
    if lm::enabled() {
        lm::assert_mutations_fail(&cfg(), MUTATIONS, 1);
    }
}
