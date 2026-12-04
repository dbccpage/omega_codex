//! Statement mutations of Regime4Renaming that must fail to compile.
//!
//! Each mutation changes a theorem statement, a definition or a fixture so that the claim becomes
//! false. A mutation that still compiles means the theorem did not carry the content it claims.
//! Gated like the other real-Lean mutation tests: the module imports MinimalSeparation, so the
//! mutants compile with plain `lean` against the built library (LEAN_PATH=.lake/build/lib/lean).
//!
//! Ported from `tests/test_regime4_renaming_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Studies/Regime4Renaming.lean"],
    mutant_file: "Regime4RenamingMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_non_injective_original_collapses",
            source: 0,
            old: "      ¬ collapsed4 markedDatum4 0 1 := by\n",
            new: "      collapsed4 markedDatum4 0 1 := by\n",
        },
        Mutation {
            label: "M2_least_pair_wrong_value",
            source: 0,
            old: "    leastCollapsedPair4 regime4Least = some (0, 1) ∧\n",
            new: "    leastCollapsedPair4 regime4Least = some (0, 2) ∧\n",
        },
        Mutation {
            label: "M3_unordered_requirement_made_ordered",
            source: 0,
            old: "def unorderedReqs4 : Regime4 := ⟨2, [1], [], [(1, 0)]⟩\n",
            new: "def unorderedReqs4 : Regime4 := ⟨2, [1], [], [(0, 1)]⟩\n",
        },
        Mutation {
            label: "M4_collapse_transport_datum_dropped",
            source: 0,
            old: "    collapsed4 s (h.dmap d) (h.dmap d') ↔ collapsed4 r d d' := by\n",
            new: "    collapsed4 s (h.dmap d) (h.dmap d) ↔ collapsed4 r d d' := by\n",
        },
        Mutation {
            label: "M5_separable_transport_datum_dropped",
            source: 0,
            old: "    separable4 s (h.dmap d) (h.dmap d') ↔ separable4 r d d' := by\n",
            new: "    separable4 s (h.dmap d) (h.dmap d) ↔ separable4 r d d' := by\n",
        },
        Mutation {
            label: "M6_double_transposition_not_bijective",
            source: 0,
            old: "  if x = 0 then 2 else if x = 1 then 3 else if x = 2 then 0 else if x = 3 then 1 else x\n",
            new: "  if x = 0 then 2 else if x = 1 then 2 else if x = 2 then 0 else if x = 3 then 1 else x\n",
        },
        Mutation {
            label: "M7_padding_not_identity_above",
            source: 0,
            old: "def padF4 (n : Nat) (f : Nat → Nat) (x : Nat) : Nat := if x < n then f x else x\n",
            new: "def padF4 (n : Nat) (f : Nat → Nat) (x : Nat) : Nat := if x < n then f x else f x\n",
        },
        Mutation {
            label: "M8_step_guard_separable_not_collapsed",
            source: 0,
            old: "  i < r.data ∧ j < r.data ∧ collapsed4 r i j ∧ applyDelta4 r δ = some s ∧\n",
            new: "  i < r.data ∧ j < r.data ∧ separable4 r i j ∧ applyDelta4 r δ = some s ∧\n",
        },
        Mutation {
            label: "M9_renaming_drops_requirements",
            source: 0,
            old: "  { r with insts := r.insts.map (mapInst4 f), reqs := r.reqs.map (mapReq4 f) }\n",
            new: "  { r with insts := r.insts.map (mapInst4 f) }\n",
        },
        Mutation {
            label: "M11_countermodel_child_ordered",
            source: 0,
            old: "def childUnordered4 : Regime4 := ⟨2, [1], [(0, [0])], [(1, 0)]⟩\n",
            new: "def childUnordered4 : Regime4 := ⟨2, [1], [(0, [0])], [(0, 1)]⟩\n",
        },
        Mutation {
            label: "M12_bound_fixture_in_range",
            source: 0,
            old: "    collapsed4 U1_4 0 5 ∧ ¬ collapsed4 U0_4 (iso4Odd.dmap 0) (iso4Odd.dmap 5) := by\n",
            new: "    collapsed4 U1_4 0 1 ∧ ¬ collapsed4 U0_4 (iso4Odd.dmap 0) (iso4Odd.dmap 1) := by\n",
        },
        Mutation {
            label: "M10_datum_renaming_theorem_pair_collapsed",
            source: 0,
            old: "    collapsed4 (mapData4 σ.f r) (σ.f d) (σ.f d') ↔ collapsed4 r d d' := by\n",
            new: "    collapsed4 (mapData4 σ.f r) (σ.f d) (σ.f d) ↔ collapsed4 r d d' := by\n",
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
