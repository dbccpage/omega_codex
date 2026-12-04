//! Statement mutations of WalkTransportCovariance that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports NaturalSectionHolonomy; LEAN_PATH points at the library build.
//!
//! Ported from `tests/test_walk_transport_covariance_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/WalkTransportCovariance.lean"],
    mutant_file: "WalkTransportCovarianceMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_composite_reverse_order",
            source: 0,
            old: "| _, _, .cons h w, x => composite t w (t _ _ h x)",
            new: "| _, _, .cons h w, x => t _ _ h (composite t w x)",
        },
        Mutation {
            label: "M2_regauge_wrong_ends",
            source: 0,
            old: "fun a b h x => gf b (t a b h (gb a x))",
            new: "fun a b h x => gf a (t a b h (gb b x))",
        },
        Mutation {
            label: "M3_conjugation_inverse_swapped",
            source: 0,
            old: "composite (regaugeT gf gb t) w x = gf c (composite t w (gb a x)) := by",
            new: "composite (regaugeT gf gb t) w x = gb c (composite t w (gf a x)) := by",
        },
        Mutation {
            label: "M4_one_end_drops_left_law",
            source: 0,
            old: "¬ ∃ gf gb : Corner → Fin 3 → Fin 3, (∀ v x, gb v (gf v x) = x) ∧\n      ∀",
            new: "¬ ∃ gf gb : Corner → Fin 3 → Fin 3,\n      ∀",
        },
        Mutation {
            label: "M5_walk_composite_wrong",
            source: 0,
            old: "walkAB x = perm3 0 2 1 x := by decide",
            new: "walkAB x = perm3 0 1 2 x := by decide",
        },
        Mutation {
            label: "M6_moved_c_left_unchanged",
            source: 0,
            old: "triT _ _ TriLink.c x = perm3 2 0 1 x",
            new: "triT _ _ TriLink.c x = perm3 2 1 0 x",
        },
        Mutation {
            label: "M7_recomposite_legacy_mut",
            source: 0,
            old: "triT) walkAB x = perm3 2 0 1 x := by",
            new: "triT) walkAB x = perm3 2 1 1 x := by",
        },
        Mutation {
            label: "M8_change_at_c0_identity",
            source: 0,
            old: "| .c0 => perm3 1 0 2",
            new: "| .c0 => perm3 0 1 2",
        },
        Mutation {
            label: "M9_one_end_a_unmoved",
            source: 0,
            old: "| _, _, .a => perm3 2 1 0",
            new: "| _, _, .a => perm3 1 2 0",
        },
        Mutation {
            label: "M10_loop_has_fixed_point",
            source: 0,
            old: "(composite triT loopABC x) ≠ x := by decide",
            new: "(composite triT loopABC x) = x := by decide",
        },
        Mutation {
            label: "M11_open_walk_conjugated_at_c0",
            source: 0,
            old: "triGauge .c2 (composite triT walkAB (triGauge .c0 x))",
            new: "triGauge .c0 (composite triT walkAB (triGauge .c0 x))",
        },
        Mutation {
            label: "M12_left_law_countermodel_with_inverse",
            source: 0,
            old: "composite (regaugeT down up loopT) loopWord (down () 0) ≠\n        down () (composite loopT loopWord 0)",
            new: "composite (regaugeT up down loopT) loopWord (up () 0) ≠\n        up () (composite loopT loopWord 0)",
        },
        Mutation {
            label: "M13_right_law_countermodel_two_sided",
            source: 0,
            old: "composite (regaugeT up down loopT) (Word.nil (Hom := loopHom) ()) 0 ≠\n      up () (composite loopT (Word.nil (Hom := loopHom) ()) (down () 0))",
            new: "composite (regaugeT up down loopT) (Word.nil (Hom := loopHom) ()) 1 ≠\n      up () (composite loopT (Word.nil (Hom := loopHom) ()) (down () 1))",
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
