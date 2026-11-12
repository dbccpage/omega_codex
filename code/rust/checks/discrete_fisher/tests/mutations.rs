//! Statement mutations of the six density-coefficient theorems of DiscreteFisher that must
//! fail to compile. The other nine mutants of the module stay in
//! tests/test_discrete_fisher_mutations.py, unchanged; these six are new and kept out of
//! Python by the repository's rule.
//!
//! Each mutation changes one statement so that it becomes false. The unmutated source is
//! compiled first as a control. For every mutant the test also appends one `example : False`
//! that applies the mutated theorem itself to concrete integers, and requires every error of
//! the mutant to lie before the appended block: the mutated statement elaborates and is false.
//!
//! Gated like the other real-Lean mutation tests: set OMEGA_TEST_LEAN_MUTATIONS=1 and have
//! `lean` (the pinned toolchain) on PATH. Without the variable every test returns at once,
//! so an ungated run says nothing about the mutants.
//!
//! Variants left out because the changed statement is still true:
//! - swapping `d1` and `d2` in the conclusion of `density_coeff_unique`;
//! - writing `2 * c = p + q` for `p + q = 2 * c` in `density_coeff_zero_iff`.

use std::path::{Path, PathBuf};
use std::process::Command;

const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M10_cross_without_the_factor_two",
        "    d * (2 * c) = 2 * (2 * c - p - q) ↔ d * c + (p + q - 2 * c) = 0 := by\n",
        "    d * c = 2 * (2 * c - p - q) ↔ d * c + (p + q - 2 * c) = 0 := by\n",
    ),
    (
        "M11_density_change_without_the_factor_two_c",
        "    (∀ e : Int, e * (2 * (2 * c - p - q)) = d * (e * (2 * c))) ↔\n",
        "    (∀ e : Int, e * (2 * (2 * c - p - q)) = d * (e * c)) ↔\n",
    ),
    (
        "M12_unique_without_a_nonzero_amplitude",
        "theorem density_coeff_unique (p c q d1 d2 : Int) (hc : c ≠ 0)\n",
        "theorem density_coeff_unique (p c q d1 d2 : Int)\n",
    ),
    (
        "M13_zero_coefficient_means_sum_equals_middle",
        "    (h : d * c + (p + q - 2 * c) = 0) : d = 0 ↔ p + q = 2 * c := by\n",
        "    (h : d * c + (p + q - 2 * c) = 0) : d = 0 ↔ p + q = c := by\n",
    ),
    (
        "M14_uniqueness_holds_at_a_zero_amplitude",
        "    ¬ ∀ p c q d1 d2 : Int, d1 * c + (p + q - 2 * c) = 0 → d2 * c + (p + q - 2 * c) = 0 →\n",
        "    ∀ p c q d1 d2 : Int, d1 * c + (p + q - 2 * c) = 0 → d2 * c + (p + q - 2 * c) = 0 →\n",
    ),
    (
        "M15_no_integer_coefficient_for_an_even_difference",
        "    ¬ ∃ d : Int, d * 2 + (0 + 1 - 2 * 2) = 0 := by\n",
        "    ¬ ∃ d : Int, d * 2 + (0 + 2 - 2 * 2) = 0 := by\n",
    ),
];

/// Counterexamples, checked in the mutant file against the mutated theorem itself.
const WITNESSES: &[(&str, &str)] = &[
    // p = 0, c = 1, q = 0, d = 2 satisfies 2 * 1 + (0 - 2) = 0, and 2 * 1 is not 4.
    ("M10_cross_without_the_factor_two", "absurd ((density_coeff_cross 0 1 0 2).2 (by decide)) (by decide)"),
    // The same entries and the move 1: 4 on the left, 2 on the right.
    (
        "M11_density_change_without_the_factor_two_c",
        "absurd ((density_coeff_all_moves 0 1 0 2).2 (by decide) 1) (by decide)",
    ),
    // c = 0, p + q = 0: d = 0 and d = 1 both satisfy the equation.
    (
        "M12_unique_without_a_nonzero_amplitude",
        "absurd (density_coeff_unique 0 0 0 0 1 (by decide) (by decide)) (by decide)",
    ),
    // 1, 1, 1 with d = 0: the coefficient is zero and 1 + 1 is not 1.
    (
        "M13_zero_coefficient_means_sum_equals_middle",
        "absurd ((density_coeff_zero_iff 1 1 1 0 (by decide) (by decide)).1 rfl) (by decide)",
    ),
    // The same witness as for M12, now against the unnegated statement.
    (
        "M14_uniqueness_holds_at_a_zero_amplitude",
        "absurd (density_coeff_unique_needs_nonzero 0 0 0 0 1 (by decide) (by decide)) (by decide)",
    ),
    // d = 1 solves d * 2 = 2.
    ("M15_no_integer_coefficient_for_an_even_difference", "density_coeff_not_integral ⟨1, by decide⟩"),
];

const WITNESS_HEADER: &str = "\n-- witness block\nnamespace WitnessedDifference.DiscreteFisher\n";
const WITNESS_FOOTER: &str = "end WitnessedDifference.DiscreteFisher\n";

fn gated() -> bool {
    std::env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() == Ok("1")
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..").canonicalize().unwrap()
}

fn original() -> String {
    std::fs::read_to_string(root().join("lean4/WitnessedDifference/DiscreteFisher.lean"))
        .unwrap()
        .replace("\r\n", "\n")
}

struct Outcome {
    code: i32,
    output: String,
}

fn compile(label: &str, text: &str) -> Outcome {
    let dir = std::env::temp_dir().join(format!("df_mutant_{}_{}", std::process::id(), label));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("DiscreteFisherMutant.lean");
    std::fs::write(&path, text).unwrap();
    let out = Command::new("lean").arg(&path).current_dir(root()).output().expect("run lean");
    let _ = std::fs::remove_dir_all(&dir);
    Outcome {
        code: out.status.code().unwrap_or(-1),
        output: String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr),
    }
}

/// Line numbers of `DiscreteFisherMutant.lean:<line>:<col>: error`.
fn error_lines(output: &str) -> Vec<usize> {
    let key = "DiscreteFisherMutant.lean:";
    let mut lines = vec![];
    for (i, _) in output.match_indices(key) {
        let rest = &output[i + key.len()..];
        let mut parts = rest.splitn(3, ':');
        let (Some(l), Some(c), Some(tail)) = (parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        if l.parse::<usize>().is_ok() && c.parse::<usize>().is_ok() && tail.starts_with(" error") {
            lines.push(l.parse().unwrap());
        }
    }
    lines
}

fn mutant(old: &str, new: &str) -> String {
    let src = original();
    assert_eq!(src.matches(old).count(), 1, "target not unique: {old}");
    src.replacen(old, new, 1)
}

#[test]
fn original_compiles() {
    if !gated() {
        return;
    }
    let r = compile("original", &original());
    assert_eq!(r.code, 0, "{}", r.output);
}

#[test]
fn witness_block_compiles_on_the_original() {
    if !gated() {
        return;
    }
    let r = compile("header", &(original() + WITNESS_HEADER + WITNESS_FOOTER));
    assert_eq!(r.code, 0, "{}", r.output);
}

#[test]
fn witness_labels_name_mutations() {
    let labels: Vec<&str> = MUTATIONS.iter().map(|m| m.0).collect();
    assert_eq!(WITNESSES.len(), MUTATIONS.len());
    for (w, _) in WITNESSES {
        assert!(labels.contains(w), "{w}");
    }
}

#[test]
fn mutations_fail_to_compile() {
    if !gated() {
        return;
    }
    for (label, old, new) in MUTATIONS {
        let r = compile(label, &mutant(old, new));
        assert_ne!(r.code, 0, "{label} still compiles");
    }
}

#[test]
fn witnessed_mutants_are_false_statements() {
    if !gated() {
        return;
    }
    for (label, term) in WITNESSES {
        let (_, old, new) = MUTATIONS.iter().find(|m| m.0 == *label).unwrap();
        let m = mutant(old, new);
        let block_start = m.matches('\n').count() + 2;
        let text = format!("{m}{WITNESS_HEADER}example : False :=\n  {term}\n{WITNESS_FOOTER}");
        let r = compile(label, &text);
        let lines = error_lines(&r.output);
        assert_ne!(r.code, 0, "{label} still compiles");
        assert!(!lines.is_empty(), "{label}: no located error\n{}", r.output);
        assert!(
            *lines.iter().max().unwrap() < block_start,
            "{label}: the witness does not refute the mutated statement (inconclusive)\n{}",
            r.output
        );
    }
}

/// Each witness, appended to the unmutated source, must fail: it refutes only the mutant.
#[test]
fn witnesses_fail_on_the_original() {
    if !gated() {
        return;
    }
    for (label, term) in WITNESSES {
        let text = format!("{}{WITNESS_HEADER}example : False :=\n  {term}\n{WITNESS_FOOTER}", original());
        let r = compile(&format!("orig_{label}"), &text);
        assert_ne!(r.code, 0, "{label}: witness proves False against the original");
    }
}
