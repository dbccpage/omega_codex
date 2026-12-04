//! Statement mutations of LocalStrategyCapacity that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition or one table entry so that
//! a statement becomes false: a threshold is lowered or raised by one, a strict bound is
//! made non-strict, an alphabet size is shrunk, the finite declaration is allowed to grow
//! with the chain length, the set of indices on which locality is asked is shrunk, the
//! radius at which all-index locality collapses is lowered, or one entry of a supplied
//! colour table is changed.
//!
//! A nonzero exit code is not accepted as evidence by itself. For every mutant the test
//! also checks where and how the compilation fails: the first error has to lie in the
//! declaration named in EXPECTED_FAILURE, which is the first statement that the mutation
//! makes false, and it has to be of the stated kind. The two kinds are an arithmetic step
//! that `omega` cannot derive from the mutated bound, and a finite check that `decide`
//! evaluates to false. The module hands each mutated bound to such a step instead of
//! matching it against the original constant, so the first error is the arithmetic or the
//! finite check that the false statement lacks. A broken rewrite or a type mismatch
//! against the unmutated constant is not counted as a failure of the right kind.
//!
//! Gated like the other real-Lean mutation tests. The module imports
//! ProfilePreorderAndGenerator, so the mutants compile with plain `lean` against the
//! already built library in `.lake/build/lib/lean`.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/LocalStrategyCapacity.lean";
const STEM: &str = "LocalStrategyCapacity";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M1_collision_non_strict",
        "    (hbound : ∀ x, x < N → f x < M) (hlt : M < N) :\n",
        "    (hbound : ∀ x, x < N → f x < M) (hlt : M ≤ N) :\n",
    ),
    (
        "M2_collision_iff_threshold",
        concat!(
            "    (∀ f : Nat → Nat, (∀ x, x < N → f x < M) → ∃ p q, p < q ∧ q < N ∧ f p = f q) ↔\n",
            "      M < N := by\n",
        ),
        concat!(
            "    (∀ f : Nat → Nat, (∀ x, x < N → f x < M) → ∃ p q, p < q ∧ q < N ∧ f p = f q) ↔\n",
            "      M ≤ N := by\n",
        ),
    ),
    (
        "M3_window_count_exponent",
        concat!(
            "    (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :\n",
            "    ∃ i j, i < j ∧ d < i ∧ j + d < n ∧\n",
        ),
        concat!(
            "    (hn : k ^ (2 * d) + 2 * d + 2 ≤ n) :\n",
            "    ∃ i j, i < j ∧ d < i ∧ j + d < n ∧\n",
        ),
    ),
    (
        "M4_capacity_threshold_lowered",
        concat!(
            "    (hloc : ViewLocal v colour d n)\n",
            "    (hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) :\n",
        ),
        concat!(
            "    (hloc : ViewLocal v colour d n)\n",
            "    (hn : k ^ (2 * d + 1) + 2 * d + 1 ≤ n) :\n",
        ),
    ),
    (
        "M5_locality_guard_shrunk",
        "  ∃ g : List Nat → β, ∀ i, d < i → i + d < n → v i = g (colourBall colour i d)\n",
        "  ∃ g : List Nat → β, ∀ i, d < i → i + d + 1 < n → v i = g (colourBall colour i d)\n",
    ),
    (
        "M6_radius_zero_threshold_raised",
        "        k ^ (2 * 0 + 1) + 2 * 0 + 2 ≤ n := by\n",
        "        k ^ (2 * 0 + 1) + 2 * 0 + 3 ≤ n := by\n",
    ),
    (
        "M7_debruijn_table_entry",
        "  if x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 then 1 else 0\n",
        "  if x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 9 then 1 else 0\n",
    ),
    (
        "M8_finite_declaration_grows_with_stage",
        "  ∀ n x, x ≤ n → S.colour n x < k\n",
        "  ∀ n x, x ≤ n → S.colour n x < k + n\n",
    ),
    (
        "M9_inherited_obstruction_threshold",
        "    (∃ i j, BaseObstructed n i j) ↔ 3 ≤ n := by\n",
        "    (∃ i j, BaseObstructed n i j) ↔ 2 ≤ n := by\n",
    ),
    (
        "M10_exclusion_threshold_lowered",
        "    (∀ n, k ^ (2 * d + 1) + 2 * d + 2 ≤ n → ¬ ClearsOn S n) ∧\n",
        "    (∀ n, k ^ (2 * d + 1) + 2 * d + 1 ≤ n → ¬ ClearsOn S n) ∧\n",
    ),
    (
        "M11_bare_clears_one_more",
        "theorem bare_clearsOn_iff (n : Nat) : ClearsOn bare n ↔ n < 3 := by\n",
        "theorem bare_clearsOn_iff (n : Nat) : ClearsOn bare n ↔ n < 4 := by\n",
    ),
    (
        "M12_depth_two_clears_one_more",
        "theorem depthTwo_clearsOn_iff (n : Nat) : ClearsOn depthTwo n ↔ n ≤ 4 := by\n",
        "theorem depthTwo_clearsOn_iff (n : Nat) : ClearsOn depthTwo n ↔ n ≤ 5 := by\n",
    ),
    (
        "M13_bare_alphabet_shrunk",
        "    FiniteDeclaration 8 bare ∧ ¬ IdentityGrade bare ∧ ∀ n, ClearsOn bare n ↔ n < 3 := by\n",
        "    FiniteDeclaration 7 bare ∧ ¬ IdentityGrade bare ∧ ∀ n, ClearsOn bare n ↔ n < 3 := by\n",
    ),
    (
        "M14_stagewise_alphabet_shrunk",
        "      (∀ n x, 2 ≤ n → stagewiseFreshMark.colour n x < n - 1) ∧\n",
        "      (∀ n x, 2 ≤ n → stagewiseFreshMark.colour n x < n - 2) ∧\n",
    ),
    (
        "M15_minimum_alphabet_off_by_one",
        "    (∃ S : LocalStrategy 0, FiniteDeclaration k S ∧ ClearsOn S n) ↔ n < k + 2 := by\n",
        "    (∃ S : LocalStrategy 0, FiniteDeclaration k S ∧ ClearsOn S n) ↔ n < k + 3 := by\n",
    ),
    (
        "M16_signature_threshold_non_strict",
        "    (hlen : ∀ x, x < n → (sig x).length = w) (hn : 2 ^ w < n) :\n",
        "    (hlen : ∀ x, x < n → (sig x).length = w) (hn : 2 ^ w ≤ n) :\n",
    ),
    (
        "M17_signature_exact_threshold",
        "        ∃ p q, p < q ∧ q < n ∧ sig p = sig q) ↔ 2 ^ w < n := by\n",
        "        ∃ p q, p < q ∧ q < n ∧ sig p = sig q) ↔ 2 ^ w ≤ n := by\n",
    ),
    (
        "M18_all_index_collapse_radius_one",
        "    (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n)\n",
        "    (d n : Nat) (hd : 1 ≤ d) (hn : 3 ≤ n)\n",
    ),
    (
        "M19_radius_two_word_entry",
        "def radiusTwoColour (x : Nat) : Nat := (4980111296 / 2 ^ x) % 2\n",
        "def radiusTwoColour (x : Nat) : Nat := (4980111232 / 2 ^ x) % 2\n",
    ),
    (
        "M20_radius_two_clears_one_more",
        "      ∀ n, ClearsOn radiusTwoMember n ↔ n < 2 ^ (2 * 2 + 1) + 2 * 2 + 2 := by\n",
        "      ∀ n, ClearsOn radiusTwoMember n ↔ n < 2 ^ (2 * 2 + 1) + 2 * 2 + 3 := by\n",
    ),
];

// label -> (declaration in which the first error has to lie, kind of that error)
/// (label, declaration where the first error must lie, kind of that error)
const EXPECTED_FAILURE: &[(&str, &str, &str)] = &[
    ("M1_collision_non_strict", "collision_of_lt", "omega"),
    ("M2_collision_iff_threshold", "collision_forced_iff", "omega"),
    ("M3_window_count_exponent", "colour_window_collision", "omega"),
    ("M4_capacity_threshold_lowered", "capacity_bound", "omega"),
    ("M5_locality_guard_shrunk", "local_view_blind", "omega"),
    ("M6_radius_zero_threshold_raised", "local_view_can_separate", "omega"),
    ("M7_debruijn_table_entry", "radius_one_separates_below_threshold", "decide"),
    ("M8_finite_declaration_grows_with_stage", "finite_local_not_clears", "omega"),
    ("M9_inherited_obstruction_threshold", "inherited_obstruction_iff", "omega"),
    ("M10_exclusion_threshold_lowered", "g1_class_exclusion", "omega"),
    ("M11_bare_clears_one_more", "bare_clearsOn_iff", "omega"),
    ("M12_depth_two_clears_one_more", "depthTwo_clearsOn_iff", "omega"),
    ("M13_bare_alphabet_shrunk", "bare_classification", "omega"),
    ("M14_stagewise_alphabet_shrunk", "stagewise_classification", "omega"),
    ("M15_minimum_alphabet_off_by_one", "radius_zero_minimum_alphabet", "omega"),
    ("M16_signature_threshold_non_strict", "signature_capacity", "omega"),
    ("M17_signature_exact_threshold", "signature_capacity_exact", "omega"),
    ("M18_all_index_collapse_radius_one", "all_index_locality_collapses", "omega"),
    ("M19_radius_two_word_entry", "radiusTwo_classification", "decide"),
    ("M20_radius_two_clears_one_more", "radiusTwo_classification", "omega"),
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

/// (line, message) of the error with the smallest position (one per output row), or None.
fn first_error(output: &str) -> Option<(usize, String)> {
    let mut errors: Vec<(usize, usize, String)> = Vec::new();
    let mut last_row: Option<*const u8> = None;
    for l in lm::located(output, "error") {
        if last_row == Some(l.row.as_ptr()) {
            continue;
        }
        if let Some(message) = l.after.strip_prefix(": ") {
            last_row = Some(l.row.as_ptr());
            errors.push((l.line, l.col, message.to_string()));
        }
    }
    errors.into_iter().min().map(|(line, _, message)| (line, message))
}

/// Name of the last theorem, def or structure that starts at or before `line`.
fn enclosing_declaration(text: &str, line: usize) -> Option<String> {
    let mut name = None;
    for (k, row) in text.lines().enumerate() {
        if k + 1 > line {
            break;
        }
        if let Some((_, rest)) = lm::header(row, &["theorem", "def", "structure"]) {
            let token = lm::first_token(rest, &[]);
            if !token.is_empty() {
                name = Some(token.to_string());
            }
        }
    }
    name
}

/// The first line of the Lean message is of the stated kind: an arithmetic step `omega`
/// cannot derive, or a finite check `decide` evaluates to false.
fn is_kind(kind: &str, message: &str) -> bool {
    match kind {
        "omega" => lm::has_with_word_between(message, "omega could not ", " the goal"),
        "decide" => lm::has_with_word_between(message, "`decide` ", " that the proposition"),
        _ => false,
    }
}

/// Needs no compiler.
#[test]
fn test_every_mutation_has_an_expected_failure() {
    let mut a: Vec<&str> = MUTATIONS.iter().map(|m| m.0).collect();
    let mut b: Vec<&str> = EXPECTED_FAILURE.iter().map(|m| m.0).collect();
    a.sort();
    b.sort();
    assert_eq!(a, b);
    for (label, _, kind) in EXPECTED_FAILURE {
        assert!(*kind == "omega" || *kind == "decide", "{label}");
    }
}

/// Needs no compiler: the helpers on fixed text.
#[test]
fn helpers_read_lean_output() {
    let out = "x.lean:9:4: error: later\nx.lean:5:2: error: omega could not prove the goal\nx.lean:5:1: warning: w\n";
    assert_eq!(first_error(out), Some((5, "omega could not prove the goal".to_string())));
    assert!(is_kind("omega", "omega could not prove the goal") && !is_kind("decide", "omega could not prove the goal"));
    assert!(is_kind("decide", "`decide` proved that the proposition"));
    assert_eq!(enclosing_declaration("theorem a : True :=\n  trivial\ndef b := 1\n", 2).as_deref(), Some("a"));
}

/// Each mutant must fail to compile; its first error must lie in the expected declaration
/// and be of the expected kind.
#[test]
fn test_mutations_fail_to_compile() {
    if !lm::enabled() {
        return;
    }
    let original = cfg().original();
    let mut failures = Vec::new();
    for (label, old, new) in MUTATIONS {
        let mutant = lm::mutate(&original, label, old, new);
        let result = cfg().compile(&mutant).expect("compile timed out");
        if result.ok() {
            failures.push(format!("{label} still compiles"));
            continue;
        }
        let (_, declaration, kind) = EXPECTED_FAILURE.iter().find(|e| e.0 == *label).expect("expected failure");
        let Some((line, message)) = first_error(&result.out) else {
            failures.push(format!("{label} reported no error position"));
            continue;
        };
        let at = enclosing_declaration(&mutant, line);
        if at.as_deref() != Some(*declaration) {
            failures.push(format!("{label} fails first at line {line} in {at:?}: {message}"));
        } else if !is_kind(kind, &message) {
            failures.push(format!("{label}: not a failure of kind {kind}: {message}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
