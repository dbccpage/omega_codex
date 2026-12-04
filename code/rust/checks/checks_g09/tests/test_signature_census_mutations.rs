//! Statement mutations of SignatureCensus that must fail to compile.
//!
//! Each mutation changes a criterion, a count, a witness table, a predicate together with its
//! decided reading, or a bound, so that the statement becomes false. A mutation that still
//! compiles means the theorem did not carry the content it claims. Each mutation also names
//! the declaration where the first error must appear: for most mutants this is a decided
//! statement (`retention_witness_check`, `functional_witness_check`, a count), so the failure
//! is the refutation itself and not a broken proof. Gated like the other real-Lean mutation
//! tests. The module imports FunctionalClassification; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{declaration_at, gate_on, Harness};
use checks_g09::textscan::located_errors;

const HARNESS: Harness = Harness::new("fm/lean/WitnessedDifference/SignatureCensus.lean", "SignatureCensusMutant.lean");

// label -> (expected declaration of the first error, [(old, new), ...])
const RW: &str = "retention_witness_check";
const FW: &str = "functional_witness_check";

/// label, declaration where the first error must appear, edits (text to replace, replacement)
type Row = (&'static str, &'static str, &'static [(&'static str, &'static str)]);

const MUTATIONS: &[Row] = &[
    ("M1_singleton_may_be_active", RW, &[
        (
            "b.V && b.O && !b.T && b.K && !b.A",
            "b.V && b.O && !b.T && b.K",
        ),
    ]),
    ("M2_drop_observable_forces_minimal", RW, &[
        (
            "!(b.O && !b.T && !b.K) && (b.A",
            "(b.A",
        ),
    ]),
    ("M3_inactive_minimal_iff_observable_only", RW, &[
        (
            "(b.K == (b.O && !b.T))",
            "(b.K == b.O)",
        ),
    ]),
    ("M4_retention_count_18", "retention_count", &[
        (
            "(allRSigs.filter rcrit).length = 19",
            "(allRSigs.filter rcrit).length = 18",
        ),
    ]),
    ("M5_functional_drop_stability_inheritance", FW, &[
        (
            "(b.B || b.F) && !(b.F && b.P && !b.S)",
            "(b.B || b.F)",
        ),
    ]),
    ("M6_functional_linked_needs_blind_spot", "fcrit_of_constraints", &[
        (
            "(b.B || b.F) && !(b.F && b.P && !b.S)",
            "b.B && !(b.F && b.P && !b.S)",
        ),
    ]),
    ("M7_functional_count_21", "functional_count", &[
        (
            "(allFSigs.filter fcrit).length = 20",
            "(allFSigs.filter fcrit).length = 21",
        ),
    ]),
    ("M8_saturating_step_is_identity", RW, &[
        (
            "else if K then min (x + 1) (n - 1)",
            "else if K then min x (n - 1)",
        ),
    ]),
    ("M9_functional_table_entry_wrong", FW, &[
        (
            "| true, true, false, true => ([0, 0, 0], [2, 2, 2])",
            "| true, true, false, true => ([0, 0, 1], [2, 2, 2])",
        ),
    ]),
    ("M10_retention_witness_three_states", RW, &[
        (
            "(rwit ⟨N, V, O, T, K, A⟩).n ≤ 4 := by",
            "(rwit ⟨N, V, O, T, K, A⟩).n ≤ 3 := by",
        ),
    ]),
    ("M11_functional_witness_two_states", FW, &[
        (
            "(fwit ⟨F, P, S, C, B⟩).n ≤ 3 := by",
            "(fwit ⟨F, P, S, C, B⟩).n ≤ 2 := by",
        ),
    ]),
    ("M12_minimal_read_as_immediate_injectivity", RW, &[
        (
            "∀ x y, BehavioralEq act (fun x => recog (raw x)) x y → x = y",
            "∀ x y, recog (raw x) = recog (raw y) → x = y",
        ),
        (
            "decide (∀ x y : Fin m.n, x ≠ y → ∃ k : Fin m.n,\n      m.obs (run m.act (List.replicate k.val ()) x) ≠ m.obs (run m.act (List.replicate k.val ()) y))",
            "decide (∀ x y : Fin m.n, x ≠ y → m.obs x ≠ m.obs y)",
        ),
    ]),
    ("M13_tolerance_read_as_state_collision", RW, &[
        (
            "∃ x y, raw x ≠ raw y ∧ recog (raw x) = recog (raw y)",
            "∃ x y : X, x ≠ y ∧ recog (raw x) = recog (raw y)",
        ),
        (
            "m.rawF x ≠ m.rawF y ∧ m.obs x = m.obs y",
            "x ≠ y ∧ m.obs x = m.obs y",
        ),
    ]),
    ("M14_active_negated", RW, &[
        (
            "(b.A = true ↔ Active act)",
            "(b.A = true ↔ ¬ Active act)",
        ),
        (
            "(b.A == decide (∃ x : Fin m.n, m.act () x ≠ x))",
            "(b.A == !decide (∃ x : Fin m.n, m.act () x ≠ x))",
        ),
    ]),
    ("M15_trivial_tuple_not_minimal", "retention_trivial_unique", &[
        (
            "= [⟨false, true, true, false, true, false⟩]",
            "= [⟨false, true, true, false, false, false⟩]",
        ),
    ]),
    ("M16_witness_drops_acceptance", "retention_witness_matches", &[
        (
            "theorem retention_witness_matches (b : RSig) (h : rcrit b = true) :",
            "theorem retention_witness_matches (b : RSig) :",
        ),
    ]),
    ("M16b_witness_check_drops_acceptance", RW, &[
        (
            "    rcrit ⟨N, V, O, T, K, A⟩ = true →\n      rcheck",
            "      rcheck",
        ),
    ]),
    ("M17_functional_witness_drops_acceptance", "functional_witness_matches", &[
        (
            "theorem functional_witness_matches (b : FSig) (h : fcrit b = true) :",
            "theorem functional_witness_matches (b : FSig) :",
        ),
    ]),
    ("M17b_functional_check_drops_acceptance", FW, &[
        (
            "    fcrit ⟨F, P, S, C, B⟩ = true →\n      fcheck",
            "      fcheck",
        ),
    ]),
    ("M18_calibration_flag_ignored", FW, &[
        (
            "(if b.C then r else r + 1)",
            "r",
        ),
    ]),
    ("M19_inactive_drops_reversible", RW, &[
        (
            "(b.V && (b.K == (b.O && !b.T)))",
            "(b.K == (b.O && !b.T))",
        ),
    ]),
    ("M20_retention_trivial_count_2", "retention_count", &[
        (
            "!b.N && rcrit b).length = 1",
            "!b.N && rcrit b).length = 2",
        ),
    ]),
    ("M21_retention_inactive_count_5", "retention_count", &[
        (
            "b.N && !b.A && rcrit b).length = 4",
            "b.N && !b.A && rcrit b).length = 5",
        ),
    ]),
    ("M22_retention_active_count_13", "retention_count", &[
        (
            "b.N && b.A && rcrit b).length = 14",
            "b.N && b.A && rcrit b).length = 13",
        ),
    ]),
    ("M23_functional_unlinked_family_7", "functional_count", &[
        (
            "!b.B && !b.F).length = 8",
            "!b.B && !b.F).length = 7",
        ),
    ]),
    ("M24_functional_instability_family_3", "functional_count", &[
        (
            "b.F && b.P && !b.S).length = 4",
            "b.F && b.P && !b.S).length = 3",
        ),
    ]),
    ("M25_exclusions_overlap", "functional_exclusions_disjoint", &[
        (
            "(b.F && b.P && !b.S)).length = 0",
            "(b.F && b.P && !b.S)).length = 1",
        ),
    ]),
];

/// Apply the edits in order; each anchor must occur exactly once in the text it is applied to.
fn apply_mutation(text: &str, edits: &[(&str, &str)]) -> Result<String, String> {
    let mut text = text.to_string();
    for (old, new) in edits {
        if text.matches(old).count() != 1 {
            return Err(format!("mutation anchor not unique: {old}"));
        }
        text = text.replacen(old, new, 1);
    }
    Ok(text)
}

/// Needs no Lean: every anchor applies, and every expected declaration is the
/// declaration in force somewhere in the unmutated source.
#[test]
fn mutation_anchors_occur_exactly_once() {
    let original = HARNESS.original();
    let lines = original.matches('\n').count() + 1;
    let declared: Vec<String> = (1..=lines).filter_map(|l| declaration_at(&original, l)).collect();
    let mut faults = Vec::new();
    for (i, (label, expected, edits)) in MUTATIONS.iter().enumerate() {
        if let Err(e) = apply_mutation(&original, edits) {
            faults.push(format!("{label}: {e}"));
        }
        if !declared.iter().any(|d| d == expected) {
            faults.push(format!("{label}: no declaration named {expected}"));
        }
        if MUTATIONS[..i].iter().any(|m| m.0 == *label) {
            faults.push(format!("{label}: label used twice"));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

/// Every mutant fails to compile, and its first error lies in the named declaration.
#[test]
fn mutations_fail_to_compile() {
    if !gate_on("mutations_fail_to_compile") {
        return;
    }
    let original = HARNESS.original();
    let mut faults = Vec::new();
    for (label, expected, edits) in MUTATIONS {
        let mutant = match apply_mutation(&original, edits) {
            Ok(m) => m,
            Err(e) => {
                faults.push(format!("{label}: {e}"));
                continue;
            }
        };
        let r = HARNESS.compile(&mutant);
        if r.ok() {
            faults.push(format!("{label} still compiles"));
            continue;
        }
        let Some(first) = located_errors(&r.out, "").into_iter().min() else {
            faults.push(format!("{label}: no error line in output\n{}", r.out));
            continue;
        };
        if declaration_at(&mutant, first).as_deref() != Some(*expected) {
            let head: String = r.out.chars().take(2000).collect();
            faults.push(format!("{label}: first error elsewhere\n{head}"));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
