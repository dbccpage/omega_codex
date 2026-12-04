//! Statement mutations of AnnulusRepairMinimum that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports WitnessedDifference.Obstruction, resolved through LEAN_PATH.
//!
//! Ported from `tests/test_annulus_repair_minimum_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/AnnulusRepairMinimum.lean"],
    mutant_file: "AnnulusRepairMinimumMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_bound_strict",
            source: 0,
            old: "theorem residual_lower_bound (f : Fin 6 → Int) : 9 ≤ residual f := by",
            new: "theorem residual_lower_bound (f : Fin 6 → Int) : 10 ≤ residual f := by",
        },
        Mutation {
            label: "M2_primal_residual_literal",
            source: 0,
            old: "theorem residual_at_primal : residual primal = 9 := by",
            new: "theorem residual_at_primal : residual primal = 8 := by",
        },
        Mutation {
            label: "M3_pairing_literal",
            source: 0,
            old: "dual e * delta e) = 9 := by",
            new: "dual e * delta e) = 8 := by",
        },
        Mutation {
            label: "M4_circulation_literal",
            source: 0,
            old: "theorem circulation_delta : circ delta = 3 := by",
            new: "theorem circulation_delta : circ delta = 2 := by",
        },
        Mutation {
            label: "M5_dual_coefficient_flipped",
            source: 0,
            old: "  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => -1 | .e14 => -1 | .e25 => -1",
            new: "  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => -1 | .e14 => -1 | .e25 => 1",
        },
        Mutation {
            label: "M6_delta_not_closed",
            source: 0,
            old: "  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => 0 | .e14 => 0 | .e25 => 0",
            new: "  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => 0 | .e14 => 1 | .e25 => 0",
        },
        Mutation {
            label: "M7_primal_changed",
            source: 0,
            old: "  | 0 => 0 | 1 => -2 | 2 => -1 | 3 => 0 | 4 => -2 | 5 => -1",
            new: "  | 0 => 0 | 1 => -2 | 2 => -1 | 3 => 0 | 4 => -2 | 5 => 0",
        },
        Mutation {
            label: "M8_coboundary_sign",
            source: 0,
            old: "def d0 (f : Fin 6 → Int) (e : Edge) : Int := f (tgt e) - f (src e)",
            new: "def d0 (f : Fin 6 → Int) (e : Edge) : Int := f (tgt e) + f (src e)",
        },
        Mutation {
            label: "M9_weight_two",
            source: 0,
            old: "def unitW : Edge → Int := fun _ => 1",
            new: "def unitW : Edge → Int := fun _ => 2",
        },
        Mutation {
            label: "M10_triangle_edge_wrong",
            source: 0,
            old: "  | .t014 => (.e01, .e14, .e04) | .t034",
            new: "  | .t014 => (.e01, .e14, .e03) | .t034",
        },
        Mutation {
            label: "M11_perturbed_fixture_unperturbed",
            source: 0,
            old: "  | .e25 => 0\n  | e => dual e",
            new: "  | .e25 => -1\n  | e => dual e",
        },
        Mutation {
            label: "M12_scaled_pairing_literal",
            source: 0,
            old: "dual e * delta e) = 18 ∧",
            new: "dual e * delta e) = 17 ∧",
        },
        Mutation {
            label: "M14_not_exact_statement",
            source: 0,
            old: "¬ ∃ f : Fin 6 → Int, ∀ e, d0 f e = delta e",
            new: "¬ ∃ f : Fin 6 → Int, ∀ e, d0 f e = d0 primal e",
        },
        Mutation {
            label: "M15_repair_not_free_statement",
            source: 0,
            old: "residual f ≠ 0 := by",
            new: "residual f ≠ 9 := by",
        },
        Mutation {
            label: "M16_zero_literal",
            source: 0,
            old: "residual (fun _ => 0) = 9",
            new: "residual (fun _ => 0) = 8",
        },
        Mutation {
            label: "M17_overshoot_literal",
            source: 0,
            old: "exactC e * exactC e) = 4",
            new: "exactC e * exactC e) = 3",
        },
        Mutation {
            label: "M18_box_le_eight",
            source: 0,
            old: "sumOver allEdges (fun e => y e * delta e) ≤ 9 := by\n  have h",
            new: "sumOver allEdges (fun e => y e * delta e) ≤ 8 := by\n  have h",
        },
        Mutation {
            label: "M13_minimum_wrong_direction",
            source: 0,
            old: "theorem residual_minimum (f : Fin 6 → Int) : residual primal ≤ residual f :=",
            new: "theorem residual_minimum (f : Fin 6 → Int) : residual f ≤ residual primal :=",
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
