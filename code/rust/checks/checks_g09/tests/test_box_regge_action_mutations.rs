//! Statement mutations of `WitnessedDifference.BoxReggeAction` (DER-12700) that must fail to
//! compile.
//!
//! Each row makes a definition or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_flat_at_three_cells",
        "def deficit (h : Hinge) : Int := 4 - (h.cells : Int)",
        "def deficit (h : Hinge) : Int := 3 - (h.cells : Int)",
    ),
    (
        "M02_step_with_a_remainder",
        "    action hs (fun z => L z + δ z) = action hs L + action hs δ := by",
        "    action hs (fun z => L z + δ z) = action hs L + action hs δ + 1 := by",
    ),
    (
        "M03_first_variation_doubled",
        "    action hs (fun w => L w + e * unit z w) = action hs L + e * zoneTotal hs z := by",
        "    action hs (fun w => L w + e * unit z w) = action hs L + 2 * e * zoneTotal hs z := by",
    ),
    (
        "M04_boundary_zones_also_constrained",
        "    Stationary hs fixed ↔ ∀ z, fixed z = false → zoneTotal hs z = 0 := by",
        "    Stationary hs fixed ↔ ∀ z, zoneTotal hs z = 0 := by",
    ),
    (
        "M05_per_zone_claimed_per_hinge",
        "    Stationary mixedTable (fun _ => false) ∧ ∀ h ∈ mixedTable, deficit h ≠ 0 := by",
        "    ¬ Stationary mixedTable (fun _ => false) ∧ ∀ h ∈ mixedTable, deficit h ≠ 0 := by",
    ),
    (
        "M06_four_cube_edges_in_four_facets",
        "theorem tess_cells : ∀ h ∈ tess, h.cells = 3 := by decide",
        "theorem tess_cells : ∀ h ∈ tess, h.cells = 4 := by decide",
    ),
    (
        "M07_four_cube_zone_total_off_by_one",
        "    zoneTotal tess 0 = 8 ∧ zoneTotal tess 1 = 8 ∧ zoneTotal tess 2 = 8 ∧",
        "    zoneTotal tess 0 = 9 ∧ zoneTotal tess 1 = 8 ∧ zoneTotal tess 2 = 8 ∧",
    ),
    (
        "M08_four_cube_action_with_one_zone_missing",
        "theorem tess_action (L : Nat → Int) : action tess L = 8 * (L 0 + L 1 + L 2 + L 3) := by",
        "theorem tess_action (L : Nat → Int) : action tess L = 8 * (L 0 + L 1 + L 2) := by",
    ),
    (
        "M09_shrinking_raises_the_action",
        "    action tess (fun w => L w + (-1) * unit z w) = action tess L - 8 := by",
        "    action tess (fun w => L w + (-1) * unit z w) = action tess L + 8 := by",
    ),
    (
        "M10_flat_complex_with_nonzero_action",
        "    action hs L = 0 := by\n  induction hs with\n  | nil => rfl\n  | cons h hs ih =>\n    have h4",
        "    action hs L = 1 := by\n  induction hs with\n  | nil => rfl\n  | cons h hs ih =>\n    have h4",
    ),
    (
        "M11_box_normals_not_orthogonal",
        "def normalsAtXEdge (_a _b _c : Int) : V3 × V3 := (⟨0, -1, 0⟩, ⟨0, 0, -1⟩)",
        "def normalsAtXEdge (_a _b _c : Int) : V3 × V3 := (⟨0, -1, 0⟩, ⟨0, -1, -1⟩)",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/WitnessedDifference/BoxReggeAction.lean", "BoxReggeActionMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 11);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
