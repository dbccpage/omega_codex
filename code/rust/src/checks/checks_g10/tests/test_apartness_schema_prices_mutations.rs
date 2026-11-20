//! Statement mutations of ApartnessSchemaPrices that must fail to compile.
//!
//! Each mutation swaps the logical price of a schema, drops a decidability
//! hypothesis, or flips a fixture. A mutation that still compiles means the
//! theorem did not carry the content it claims. Gated like the other real-Lean
//! mutation tests. The module is core-only with no project imports, so it is
//! compiled directly with `lean` (no `lake build` step).
//!
//! Ported from `tests/test_apartness_schema_prices_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/WitnessedDifference/ApartnessSchemaPrices.lean"],
    mutant_file: "ApartnessSchemaPricesMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_cotrans_priced_as_dne",
            source: 0,
            old: "    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM := by\n",
            new: "    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ DNE := by\n",
        },
        Mutation {
            label: "M2_stability_priced_as_wlem",
            source: 0,
            old: "    (∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ DNE := by\n",
            new: "    (∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ WLEM := by\n",
        },
        Mutation {
            label: "M3_located_priced_as_dne",
            source: 0,
            old: "    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → WLEM := by\n",
            new: "    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → DNE := by\n",
        },
        Mutation {
            label: "M4_located_without_decidability",
            source: 0,
            old: "    [inst : ∀ x y, Decidable (r x y)] : Located r :=\n",
            new: "    : Located r :=\n",
        },
        Mutation {
            label: "M5_observer_cotrans_without_decidability",
            source: 0,
            old: "    [inst : ∀ x y, Decidable (ZeroRel O x y)] : Cotrans (obsApart O) :=\n",
            new: "    : Cotrans (obsApart O) :=\n",
        },
        Mutation {
            label: "M6_oriented_edge_cotrans",
            source: 0,
            old: "    ¬ Cotrans (fun x y : Tri => x = Tri.t0 ∧ y = Tri.t1) := by\n",
            new: "    Cotrans (fun x y : Tri => x = Tri.t0 ∧ y = Tri.t1) := by\n",
        },
        Mutation {
            label: "M7_bool_fixture_not_cotrans",
            source: 0,
            old: "theorem boolObs_cotrans : Cotrans (obsApart boolObs) := by\n",
            new: "theorem boolObs_cotrans : ¬ Cotrans (obsApart boolObs) := by\n",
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
