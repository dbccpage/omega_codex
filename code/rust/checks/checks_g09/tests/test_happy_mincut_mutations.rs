//! Statement mutations of `BlackHoles.HappyMincut` (DER-12801) that must fail to compile.
//!
//! Each row makes a count or a definition of the patch false: label, text to replace,
//! replacement. Each mutant takes about a minute (`decide` over 380 intervals).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_one_more_equality",
        "intervalEntropy s l == intervalMincut s l).length = 340",
        "intervalEntropy s l == intervalMincut s l).length = 341",
    ),
    (
        "M02_no_deficits",
        "intervalEntropy s l + 1 == intervalMincut s l).length = 40",
        "intervalEntropy s l + 1 == intervalMincut s l).length = 0",
    ),
    (
        "M03_strict_bound",
        "decide (intervalEntropy s l ≤ intervalMincut s l)",
        "decide (intervalEntropy s l < intervalMincut s l)",
    ),
    (
        "M04_rank_19",
        "    gf2Rank boundaryGens20 = 20 := by",
        "    gf2Rank boundaryGens20 = 19 := by",
    ),
    (
        "M05_central_logical_x_instead_of_z",
        "    [(0,1), (0,1), (0,1), (0,1), (0,1)] ]",
        "    [(1,0), (1,0), (1,0), (1,0), (1,0)] ]",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/BlackHoles/HappyMincut.lean", "HappyMincutMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 5);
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
