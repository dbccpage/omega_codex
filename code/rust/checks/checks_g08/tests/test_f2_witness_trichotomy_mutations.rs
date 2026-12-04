//! Statement mutations of F2WitnessTrichotomy that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports FiniteWindowObstruction; each copy is compiled with `lake env lean`,
//! so the module itself need not be a build root.
//!
//! Every mutation names the declaration where the first compile error must land, and how
//! its falsity is shown:
//! * "decide": the first error is a `decide` failure in that declaration, so the kernel
//!   evaluated the mutated finite statement to false.
//! * "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
//!   with a counterexample from a fixture; all refutations are appended to the unmutated
//!   module and must compile with no `sorry`. This shows the mutated statement is false,
//!   independently of why the mutated proof script stops (for a dropped hypothesis, at the
//!   first use of its name).
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/Math/WitnessedDifference/F2WitnessTrichotomy.lean";
const STEM: &str = "F2WitnessTrichotomy";

/// (label, original text, mutated text, declaration of the first error, kind)
const MUTATIONS: &[(&str, &str, &str, &str, &str)] = &[
    // label: (old, new, declaration of the first error, kind)
    (
        "M1_separator_sound_drops_kernel",
        "(hz : Zero n (applyT A m z)) (hp : dot m a z = true) :",
        "(hp : dot m a z = true) :",
        "separator_sound",
        "refute",
    ),
    (
        "M2_adjoint_without_transpose",
        "dot m (apply A n x) z = dot n x (applyT A m z) := by",
        "dot m (apply A n x) z = dot n x (apply A m z) := by",
        "dot_apply",
        "refute",
    ),
    (
        "M3_duality_without_transpose",
        "¬ ∃ z : Vec, Zero n (applyT A m z) ∧ dot m a z = true := by",
        "¬ ∃ z : Vec, Zero n (apply A m z) ∧ dot m a z = true := by",
        "image_iff_no_separator",
        "refute",
    ),
    (
        "M4_chain_apply_drops_chain_law",
        "theorem chain_apply (B : Board) (h : ChainLaw B) (l : Vec) :",
        "theorem chain_apply (B : Board) (l : Vec) :",
        "chain_apply",
        "refute",
    ),
    (
        "M5_curvature_not_exact_drops_chain_law",
        "theorem curvature_not_exact (B : Board) (h : ChainLaw B) (a : Vec)",
        "theorem curvature_not_exact (B : Board) (a : Vec)",
        "curvature_not_exact",
        "refute",
    ),
    (
        "M6_syndrome_invariance_drops_chain_law",
        "theorem syndrome_gauge_invariant (B : Board) (h : ChainLaw B) (a l : Vec) :",
        "theorem syndrome_gauge_invariant (B : Board) (a l : Vec) :",
        "syndrome_gauge_invariant",
        "refute",
    ),
    (
        "M7_flat_invariance_drops_chain_law",
        "theorem flat_gauge_invariant (B : Board) (h : ChainLaw B) (a l : Vec) :",
        "theorem flat_gauge_invariant (B : Board) (a l : Vec) :",
        "flat_gauge_invariant",
        "refute",
    ),
    (
        "M8_unit_repair_cost_two",
        concat!(
            "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :\n",
            "    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤",
        ),
        concat!(
            "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :\n",
            "    (∀ u : Vec, GaugeExact B (vadd a u) → 2 ≤",
        ),
        "unit_repair_min",
        "refute",
    ),
    (
        "M9_unit_repair_drops_non_exact",
        "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :",
        "(hw : wt B.nE a = 1) :",
        "unit_repair_min",
        "refute",
    ),
    (
        "M10_globalH1_readout_without_non_exact",
        "(classify B a).kind = .globalH1 ↔ ChainLaw B ∧ Flat B a ∧ ¬ GaugeExact B a := by",
        "(classify B a).kind = .globalH1 ↔ ChainLaw B ∧ Flat B a := by",
        "kind_globalH1_iff",
        "refute",
    ),
    (
        "M11_separator_sector_not_closed",
        "(Flat B a ∧ ∃ z, IsSeparator B a z) :=",
        "(¬ Flat B a ∧ ∃ z, IsSeparator B a z) :=",
        "witness_trichotomy",
        "refute",
    ),
    (
        "M12_torus_class_readout_swapped",
        "classReadout logicalX = (true, false)",
        "classReadout logicalX = (false, true)",
        "torus_terminal_inadequate",
        "decide",
    ),
    (
        "M13_torus_z_separator_not_in_kernel",
        "def sepZ : Vec := vec [0, 0, 0, 0, 1, 0, 1, 0]",
        "def sepZ : Vec := vec [0, 0, 0, 0, 1, 1, 0, 0]",
        "torus_z_separator",
        "decide",
    ),
    (
        "M14_torus_face_breaks_chain_law",
        "[[1, 0, 1, 0, 1, 1, 0, 0], [0, 1",
        "[[1, 1, 1, 0, 1, 1, 0, 0], [0, 1",
        "torus_chain",
        "decide",
    ),
    (
        "M15_loop_separator_wrong",
        "IsSeparator loop (vec [1, 1, 1]) (vec [1, 1, 1])",
        "IsSeparator loop (vec [1, 1, 1]) (vec [1, 1, 0])",
        "loop_separator",
        "decide",
    ),
    (
        "M16_overlap_on_valid_board",
        "¬ Flat badBoard (vec [1, 0, 1])",
        "¬ Flat triangle (vec [1, 0, 1])",
        "badBoard_sectors_overlap",
        "decide",
    ),
    (
        "M17_simplex_dimension_wrong",
        "(15, 6) := by decide",
        "(15, 5) := by decide",
        "simplex_dims",
        "decide",
    ),
    (
        "M18_triangle_edge_wrong",
        "def triD0 : Mat := ofRows [[1, 1, 0], [0, 1, 1], [1, 0, 1]]",
        "def triD0 : Mat := ofRows [[1, 1, 0], [0, 1, 1], [1, 1, 0]]",
        "triangle_chain",
        "decide",
    ),
    (
        "M19_simplex_packet_cost_two",
        "wt (simplexBoard k).nE u = 1",
        "wt (simplexBoard k).nE u = 2",
        "simplex_packets",
        "refute",
    ),
    (
        "M20_unit_packet_drops_chain_law",
        "theorem unit_packet (B : Board) (h : ChainLaw B) (a : Vec)",
        "theorem unit_packet (B : Board) (a : Vec)",
        "unit_packet",
        "refute",
    ),
    (
        "M21_separator_sound_drops_pairing",
        "(hz : Zero n (applyT A m z)) (hp : dot m a z = true) :",
        "(hz : Zero n (applyT A m z)) :",
        "separator_sound",
        "refute",
    ),
    (
        "M22_unit_repair_drops_weight_one",
        "(hne : ¬ GaugeExact B a) (hw : wt B.nE a = 1) :",
        "(hne : ¬ GaugeExact B a) :",
        "unit_repair_min",
        "refute",
    ),
    (
        "M23_kind_invariance_arbitrary_shift",
        "(classify B (vadd a (apply B.d0 B.nV l))).kind = (classify B a).kind := by",
        "(classify B (vadd a l)).kind = (classify B a).kind := by",
        "kind_gauge_invariant",
        "refute",
    ),
    (
        "M24_sectors_exclusive_drops_chain_law",
        "theorem sectors_exclusive (B : Board) (h : ChainLaw B) (a : Vec) :",
        "theorem sectors_exclusive (B : Board) (a : Vec) :",
        "sectors_exclusive",
        "refute",
    ),
    (
        "M25_window_closed_residual_without_separator",
        "      Flat B a.1 ∧ ∃ z, IsSeparator B a.1 z := by",
        "      Flat B a.1 := by",
        "window_closedResidual_iff",
        "refute",
    ),
    (
        "M26_local_curvature_readout_flat",
        "↔ ChainLaw B ∧ ¬ Flat B a := by",
        "↔ ChainLaw B ∧ Flat B a := by",
        "kind_localCurvature_iff",
        "refute",
    ),
];

// Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
/// (label, `example (H : <mutated statement>) : False`, checked on the unmutated module)
const REFUTATIONS: &[(&str, &str)] = &[
    (
        "M1_separator_sound_drops_kernel",
        concat!(
            "\n",
            "example (H : ∀ (A : Mat) (m n : Nat) (a z : Vec), dot m a z = true →\n",
            "    ¬ ∃ l : Vec, Agree m (apply A n l) a) : False :=\n",
            "  H (fun _ _ => true) 1 1 (vec [1]) (vec [1]) (by decide) ⟨vec [1], by decide⟩\n",
        ),
    ),
    (
        "M2_adjoint_without_transpose",
        concat!(
            "\n",
            "example (H : ∀ (A : Mat) (m n : Nat) (x z : Vec),\n",
            "    dot m (apply A n x) z = dot n x (apply A m z)) : False :=\n",
            "  absurd (H (ofRows [[0, 1], [0, 0]]) 2 2 (vec [0, 1]) (vec [1, 0])) (by decide)\n",
        ),
    ),
    (
        "M3_duality_without_transpose",
        concat!(
            "\n",
            "example (H : ∀ (A : Mat) (m n : Nat) (a : Vec), (∃ l : Vec, Agree m (apply A n l) a) ↔\n",
            "    ¬ ∃ z : Vec, Zero n (apply A m z) ∧ dot m a z = true) : False := by\n",
            "  obtain ⟨l, hl⟩ := (H (ofRows [[0, 1], [0, 0]]) 2 2 (vec [0, 1])).2 (by\n",
            "    rintro ⟨z, hz, hp⟩\n",
            "    have h0 := hz 0 (by decide)\n",
            "    revert h0 hp\n",
            "    show xor (xor false (false && z 0)) (true && z 1) = true →\n",
            "      xor (xor false (false && z 0)) (true && z 1) = false → False\n",
            "    cases z 1 <;> cases z 0 <;> decide)\n",
            "  have h1 := hl 1 (by decide)\n",
            "  revert h1\n",
            "  show xor (xor false (false && l 0)) (false && l 1) = true → False\n",
            "  cases l 0 <;> cases l 1 <;> decide\n",
        ),
    ),
    (
        "M4_chain_apply_drops_chain_law",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (l : Vec), Zero B.nF (apply B.d1 B.nE (apply B.d0 B.nV l))) :\n",
            "    False := absurd (H badBoard (vec [1, 0, 0]) 0 (by decide)) (by decide)\n",
        ),
    ),
    (
        "M5_curvature_not_exact_drops_chain_law",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec), ¬ Flat B a → ¬ GaugeExact B a) : False :=\n",
            "  H badBoard _ badBoard_sectors_overlap.2 badBoard_sectors_overlap.1\n",
        ),
    ),
    (
        "M6_syndrome_invariance_drops_chain_law",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a l : Vec),\n",
            "    Agree B.nF (syndrome B (vadd a (apply B.d0 B.nV l))) (syndrome B a)) : False :=\n",
            "  absurd (H badBoard (vec [0, 0, 0]) (vec [1, 0, 0]) 0 (by decide)) (by decide)\n",
        ),
    ),
    (
        "M7_flat_invariance_drops_chain_law",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a l : Vec),\n",
            "    Flat B (vadd a (apply B.d0 B.nV l)) ↔ Flat B a) : False :=\n",
            "  absurd ((H badBoard (vec [0, 0, 0]) (vec [1, 0, 0])).2 (by decide)) (by decide)\n",
        ),
    ),
    (
        "M8_unit_repair_cost_two",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec), ¬ GaugeExact B a → wt B.nE a = 1 →\n",
            "    (∀ u : Vec, GaugeExact B (vadd a u) → 2 ≤ wt B.nE u) ∧\n",
            "      ∃ u : Vec, GaugeExact B (vadd a u) ∧ wt B.nE u = 1) : False :=\n",
            "  absurd ((H triangle (vec [1, 0, 0])\n",
            "    (curvature_not_exact triangle triangle_chain _ (by decide)) (by decide)).1\n",
            "    (vec [1, 0, 0]) ⟨vec [0, 0, 0], by decide⟩) (by decide)\n",
        ),
    ),
    (
        "M9_unit_repair_drops_non_exact",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec), wt B.nE a = 1 →\n",
            "    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧\n",
            "      ∃ u : Vec, GaugeExact B (vadd a u) ∧ wt B.nE u = 1) : False :=\n",
            "  absurd ((H ⟨1, 1, 0, fun _ _ => true, fun _ _ => false⟩ (vec [1]) (by decide)).1\n",
            "    (fun _ => false) ⟨vec [1], by decide⟩) (by decide)\n",
        ),
    ),
    (
        "M10_globalH1_readout_without_non_exact",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec),\n",
            "    (classify B a).kind = .globalH1 ↔ ChainLaw B ∧ Flat B a) : False := by\n",
            "  have h := (H triangle (vec [1, 0, 1])).2 ⟨triangle_chain, by decide⟩\n",
            "  rw [triangle_coboundary_exact] at h\n",
            "  cases h\n",
        ),
    ),
    (
        "M11_separator_sector_not_closed",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec), ¬ Flat B a ∨ (∃ l, Agree B.nE (apply B.d0 B.nV l) a) ∨\n",
            "    (¬ Flat B a ∧ ∃ z, IsSeparator B a z)) : False := by\n",
            "  have hf : Flat loop (vec [1, 1, 1]) := by decide\n",
            "  rcases H loop (vec [1, 1, 1]) with h | h | h\n",
            "  · exact h hf\n",
            "  · exact separator_not_exact _ _ _ loop_separator h\n",
            "  · exact h.1 hf\n",
        ),
    ),
    (
        "M19_simplex_packet_cost_two",
        concat!(
            "\n",
            "example (H : (∀ u : Vec, GaugeExact (simplexBoard 1) (vadd e0 u) → 1 ≤ wt (simplexBoard 1).nE u) ∧\n",
            "    ∃ u : Vec, GaugeExact (simplexBoard 1) (vadd e0 u) ∧ Flat (simplexBoard 1) (vadd e0 u) ∧\n",
            "      wt (simplexBoard 1).nE u = 2) : False := by\n",
            "  obtain ⟨u, _, hf, hw⟩ := H.2\n",
            "  have h0 := hf 0 (by decide)\n",
            "  revert h0 hw\n",
            "  show wt 3 u = 2 → bsum 3 (fun e => true && xor (decide (e = 0)) (u e)) = false → False\n",
            "  simp only [bsum, wt]\n",
            "  cases u 0 <;> cases u 1 <;> cases u 2 <;> decide\n",
        ),
    ),
    (
        "M20_unit_packet_drops_chain_law",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec), ¬ Flat B a → wt B.nE a = 1 →\n",
            "    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧\n",
            "      ∃ u : Vec, GaugeExact B (vadd a u) ∧ Flat B (vadd a u) ∧ wt B.nE u = 1) : False :=\n",
            "  absurd ((H ⟨1, 1, 1, fun _ _ => true, fun _ _ => true⟩ (vec [1]) (by decide) (by decide)).1\n",
            "    (fun _ => false) ⟨vec [1], by decide⟩) (by decide)\n",
        ),
    ),
    (
        "M21_separator_sound_drops_pairing",
        concat!(
            "\n",
            "example (H : ∀ (A : Mat) (m n : Nat) (a z : Vec), Zero n (applyT A m z) →\n",
            "    ¬ ∃ l : Vec, Agree m (apply A n l) a) : False :=\n",
            "  H (fun _ _ => true) 1 1 (vec [0]) (fun _ => false) (by decide) ⟨fun _ => false, by decide⟩\n",
        ),
    ),
    (
        "M22_unit_repair_drops_weight_one",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec), ¬ GaugeExact B a →\n",
            "    (∀ u : Vec, GaugeExact B (vadd a u) → 1 ≤ wt B.nE u) ∧\n",
            "      ∃ u : Vec, GaugeExact B (vadd a u) ∧ wt B.nE u = 1) : False := by\n",
            "  have hne : ¬ GaugeExact ⟨0, 2, 0, fun _ _ => false, fun _ _ => false⟩ (vec [1, 1]) := by\n",
            "    rintro ⟨l, hl⟩\n",
            "    exact Bool.false_ne_true (hl 0 (by decide))\n",
            "  obtain ⟨u, ⟨l, hl⟩, hw⟩ := (H _ _ hne).2\n",
            "  have h0 := hl 0 (by decide)\n",
            "  have h1 := hl 1 (by decide)\n",
            "  revert h0 h1 hw\n",
            "  show wt 2 u = 1 → false = xor true (u 0) → false = xor true (u 1) → False\n",
            "  simp only [wt]\n",
            "  cases u 0 <;> cases u 1 <;> decide\n",
        ),
    ),
    (
        "M23_kind_invariance_arbitrary_shift",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a l : Vec), (classify B (vadd a l)).kind = (classify B a).kind) :\n",
            "    False := by\n",
            "  have h1 := H triangle (vec [1, 0, 1]) (vec [1, 1, 1])\n",
            "  have e2 : (classify triangle (vadd (vec [1, 0, 1]) (vec [1, 1, 1]))).kind = .localCurvature :=\n",
            "    (kind_localCurvature_iff _ _).mpr ⟨triangle_chain, by decide⟩\n",
            "  rw [triangle_coboundary_exact, e2] at h1\n",
            "  cases h1\n",
        ),
    ),
    (
        "M24_sectors_exclusive_drops_chain_law",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec), ¬ (¬ Flat B a ∧ GaugeExact B a) ∧\n",
            "    ¬ (GaugeExact B a ∧ ∃ z, IsSeparator B a z)) : False :=\n",
            "  (H badBoard _).1 ⟨badBoard_sectors_overlap.2, badBoard_sectors_overlap.1⟩\n",
        ),
    ),
    (
        "M25_window_closed_residual_without_separator",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (h : ChainLaw B) (a : SVec B.nE),\n",
            "    FiniteWindowObstruction.ClosedResidual (window B h) a ↔ Flat B a.1) : False := by\n",
            "  obtain ⟨_, hne⟩ := (H triangle triangle_chain (svCarrier 3).zero).2 (by decide)\n",
            "  exact hne ((window_exact_iff triangle triangle_chain _).2 ⟨fun _ => false, by decide⟩)\n",
        ),
    ),
    (
        "M26_local_curvature_readout_flat",
        concat!(
            "\n",
            "example (H : ∀ (B : Board) (a : Vec),\n",
            "    (classify B a).kind = .localCurvature ↔ ChainLaw B ∧ Flat B a) : False :=\n",
            "  absurd ((H triangle (vec [1, 0, 0])).1 triangle_e0_curvature).2 (by decide)\n",
        ),
    ),
];

const KEYWORDS: &[&str] = &["theorem", "def", "abbrev", "example", "instance", "structure", "inductive"];
const NAMESPACE_END: &str = "end WitnessedDifference.F2WitnessTrichotomy";

fn cfg() -> lm::Config {
    lm::Config::lake(SOURCE, STEM, Some(900))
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

/// Needs no compiler.
#[test]
fn test_every_refute_mutation_has_a_refutation() {
    lm::assert_refute_bookkeeping(MUTATIONS, REFUTATIONS);
}

#[test]
fn test_refutations_compile() {
    if lm::enabled() {
        lm::assert_refutations_compile(&cfg(), NAMESPACE_END, REFUTATIONS);
    }
}

#[test]
fn test_mutations_fail_at_the_mutated_statement() {
    if lm::enabled() {
        lm::assert_fail_at_statement(&cfg(), MUTATIONS, KEYWORDS);
    }
}
