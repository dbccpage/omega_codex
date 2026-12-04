//! Statement mutations of `PhaseKernels.HbarTurnQuantum` (DER-11504) that must fail to compile.
//!
//! Each row makes a definition, a term or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_even_sites_need_n_units",
        "def D (N : Nat) : Nat := if N % 2 = 1 then N else 2 * N",
        "def D (N : Nat) : Nat := if N % 2 = 1 then N else N",
    ),
    (
        "M02_no_orthogonality_term",
        "(hwd : WD N M A) (ho : Orth N M A) : redDen M A = D N := by",
        "(hwd : WD N M A) : redDen M A = D N := by",
    ),
    (
        "M03_four_sites_eight_units_fail",
        "example : ∀ A, A < 4 → ¬ (WD 4 4 A ∧ Orth 4 4 A) := by",
        "example : ∀ A, A < 4 → ¬ (WD 4 8 A ∧ Orth 4 8 A) := by",
    ),
    (
        "M04_coefficient_phase_forced",
        "readout 5 2 1 = (2, 5) ∧",
        "readout 5 2 1 = (1, 5) ∧",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/HbarTurnQuantum.lean", "HbarTurnQuantumMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 4);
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
