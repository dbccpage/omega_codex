//! Statement mutations of SinkTotalisedDynamics that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports BehavioralQuotient, FiniteDistinction and GuardedHistoryCoherence;
//! LEAN_PATH points at the library build.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/Math/WitnessedDifference/SinkTotalisedDynamics.lean";
const STEM: &str = "SinkTotalisedDynamics";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    ("M1_real_state_reports_sink", "  | some s => some (report s)\n", "  | some _ => none\n"),
    (
        "M2_partial_equiv_is_sink_equality",
        "BehavioralEq (tstep step) (tobs report) (some s) (some t) := by",
        "BehavioralEq (tstep step) (tobs report) (some s) none := by",
    ),
    ("M3_shortest_drops_separation", "(hsep : answer step report s w ≠ answer step report t w) :", ":"),
    (
        "M4_shortest_strictly_shorter",
        "Wd2.WordInAlphabet alphabet v ∧ v.length ≤ w.length ∧",
        "Wd2.WordInAlphabet alphabet v ∧ v.length < w.length ∧",
    ),
    (
        "M5_swap_drops_a_letter",
        "answer step report s (a :: b :: u) = answer step report s (b :: a :: u) := by",
        "answer step report s (a :: b :: u) = answer step report s (a :: u) := by",
    ),
    (
        "M6_independent_one_order_only",
        concat!(
            "  ∃ x y, prun step s [a, b] = some x ∧ prun step s [b, a] = some y ∧\n",
            "    PartialEquiv",
        ),
        concat!(
            "  ∃ x y, prun step s [a, b] = some x ∧ (prun step s [b, a] = some y ∨ True) ∧\n",
            "    PartialEquiv",
        ),
    ),
    (
        "M7_exact_invariant_protected_mode",
        "{w v : List A} (h : TraceRel .exactState step report s0 w v) :",
        "{w v : List A} (h : TraceRel .protectedFutures step report s0 w v) :",
    ),
    ("M8_diamond_not_protected", "¬ TraceRel .exactState diamond", "¬ TraceRel .protectedFutures diamond"),
    (
        "M9_separator_one_short",
        "prun countStep a (List.replicate (a + 1) false) = none ∧",
        "prun countStep a (List.replicate a false) = none ∧",
    ),
    ("M10_minimal_one_longer", "(hw : w.length ≤ min a b) :", "(hw : w.length ≤ min a b + 1) :"),
    ("M11_classes_at_depth_plus_one", "↔ min a r = min b r := by", "↔ min a (r + 1) = min b (r + 1) := by"),
    ("M12_only_r_clip_values", "(∃ c, min c r = k) ↔ k ≤ r := by", "(∃ c, min c r = k) ↔ k < r := by"),
    ("M13_increment_clip_overflow", "then n else R.clipped + 1", "then n + 1 else R.clipped + 1"),
    (
        "M14_depth_zero_guard_refusal",
        "observeR ⟨0, k⟩ (e :: w) = .error .contextExhausted := by",
        "observeR ⟨0, k⟩ (e :: w) = .error .guardRefusal := by",
    ),
    (
        "M15_separator_depth_plus_one",
        "(ne : min a r ≠ min b r) : min a b + 1 ≤ r := by",
        "(ne : min a r ≠ min b r) : min a b + 2 ≤ r := by",
    ),
    (
        "M16_macro_words_drop_steps",
        concat!(
            "    (steps : ∀ s a, (source s a).map f = prun target (f s) (encode a)) (s : S) (w : List I) :\n",
            "    (prun source s w).map f",
        ),
        concat!(
            "    (s : S) (w : List I) :\n",
            "    (prun source s w).map f",
        ),
    ),
    (
        "M17_extension_drops_defined_run",
        "(s : S) (w : List I) (t : S) (h : prun source s w = some t) :",
        "(s : S) (w : List I) (t : S) :",
    ),
    (
        "M18_raw_commute_dropped",
        "(commute : ∀ s, prun step s [a, b] = prun step s [b, a]) (s x : S)",
        "(s x : S)",
    ),
    ("M19_report_separator_drops_depth", "(hab : a < b) (hb : b ≤ r) :", "(hab : a < b) :"),
    (
        "M20_availability_both_unavailable",
        "(ht : prun step t w = some u) :",
        "(ht : prun step t w = none) :",
    ),
    (
        "M21_same_row_drops_report",
        "(x y : S) (hr : report x = report y) (hrow : ∀ a, step x a = step y a) :",
        "(x y : S) (hrow : ∀ a, step x a = step y a) :",
    ),
    (
        "M22_sink_class_readout_some",
        "q = sinkClass step report ↔ quotientObserve (tstep step) (tobs report) q = none := by",
        "q = sinkClass step report ↔ quotientObserve (tstep step) (tobs report) q ≠ none := by",
    ),
    (
        "M23_trace_enabled_drops_start",
        concat!(
            "(s0 : S) {w v : List A} (h : TraceRel mode step report s0 w v) (r : S)\n",
            "    (hw : prun step s0 w = some r) :",
        ),
        "(s0 : S) {w v : List A} (h : TraceRel mode step report s0 w v) (r : S) :",
    ),
    (
        "M24_native_agreement_shifted",
        "(observeR ⟨r, min c r⟩ w).map pairOf = native r c w := by",
        "(observeR ⟨r, min (c + 1) r⟩ w).map pairOf = native r c w := by",
    ),
    (
        "M25_sink_alone_trivial",
        "BehavioralEq (tstep step) (tobs report) x none ↔ x = none := by",
        "BehavioralEq (tstep step) (tobs report) x none ↔ True := by",
    ),
    ("M26_partial_equiv_step_drops_equiv", "(h : PartialEquiv step report s t) (a : A) :", "(a : A) :"),
    (
        "M27_live_step_source_class",
        concat!(
            "(step s a).map (fun t => Quotient.mk (behavioralSetoid (tstep step) (tobs report))\n",
            "        (some t))",
        ),
        concat!(
            "(step s a).map (fun _ => Quotient.mk (behavioralSetoid (tstep step) (tobs report))\n",
            "        (some s))",
        ),
    ),
    (
        "M28_independent_class_same_end",
        concat!(
            "      prun step s [b, a] = some y ∧\n",
            "      Quotient.mk",
        ),
        concat!(
            "      prun step s [b, a] = some x ∧\n",
            "      Quotient.mk",
        ),
    ),
    (
        "M29_independent_not_independent",
        "(a b : A) (h : ValidOutcome step report s a b .unavailable) :",
        "(a b : A) (h : ValidOutcome step report s a b .independent) :",
    ),
    (
        "M30_distinguished_is_independent",
        concat!(
            "(.distinguished w)) :\n",
            "    ¬ Independent step report s a b := by",
        ),
        concat!(
            "(.distinguished w)) :\n",
            "    Independent step report s a b := by",
        ),
    ),
    (
        "M31_class_invariant_drops_trace",
        concat!(
            "(s0 : S) {w v : List A} (h : TraceRel mode step report s0 w v) :\n",
            "    Quotient.mk",
        ),
        concat!(
            "(s0 : S) {w v : List A} :\n",
            "    Quotient.mk",
        ),
    ),
    (
        "M32_report_minimal_one_longer",
        "(hw : w.length ≤ min (min a r) (min b r)) :",
        "(hw : w.length ≤ min (min a r) (min b r) + 1) :",
    ),
    ("M33_macro_answers_drops_reports", "    (hr : ∀ s, rt (f s) = rs s)\n", ""),
    (
        "M34_classes_words_one_longer",
        "(∀ w : List Bool, w.length ≤ r →\n",
        "(∀ w : List Bool, w.length ≤ r + 1 →\n",
    ),
    (
        "M35_singles_from_one_order",
        concat!(
            "(hx : prun step s [a, b] = some x) (hy : prun step s [b, a] = some y) :\n",
            "    (∃ x",
        ),
        concat!(
            "(hx : prun step s [a, b] = some x) :\n",
            "    (∃ x",
        ),
    ),
    (
        "M36_ctx_nonmember_is_self",
        "¬ TraceRel mode ctx (fun _ => (0 : Nat)) 0 [2, 1, 0] [2, 0, 1]",
        "¬ TraceRel mode ctx (fun _ => (0 : Nat)) 0 [2, 1, 0] [2, 1, 0]",
    ),
    ("M37_ctx_start_swap_not_exact", "  | 0, 1 => some 0\n", "  | 0, 1 => some 1\n"),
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
