//! Statement mutations of `PhaseKernels.RootOrderForced` (DER-11503) that must fail to compile.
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
        "M01_phi6_wrong",
        "phi 6 = [1, -1, 1] := by",
        "phi 6 = [1, 1, 1] := by",
    ),
    (
        "M02_two_sites_self_compose",
        "census 2 (i+1) 4 == (if (i+1) % 4 == 0 then (2, 0, 0) else (0, 0, 0))",
        "census 2 (i+1) 4 == (if (i+1) % 4 == 0 then (2, 2, 0) else (0, 0, 0))",
    ),
    (
        "M03_sixth_roots_do_not_vanish",
        "vanishes (phi 6) (counts 6 [0, 3, 0, 2, 4]) = true",
        "vanishes (phi 6) (counts 6 [0, 3, 0, 2, 2]) = true",
    ),
    (
        "M04_rival_self_composes",
        "selfCompose 4 2 (phi 2) [0, 0, 0, 1] = false",
        "selfCompose 4 2 (phi 2) [0, 0, 0, 1] = true",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/RootOrderForced.lean", "RootOrderForcedMutant.lean") }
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
