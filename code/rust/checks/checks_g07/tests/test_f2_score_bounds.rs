//! Quantitative LinearControl closure, F2 score bounds, Horner controls, and Lean oracle checks.
#[path = "../../checks_g09/tests/support/current_custody.rs"]
mod lggr_custody;
use checks_g09::lean_mutation::{gate_on, run_captured, Compiled, Harness, Mutation, TempDir};
use codex_check_common::{recorded_path, repo_root};
use omega_codex_kernels::spine::information::f2_score_bounds::{
    balanced_cap_poly, balanced_def_poly, certified_dyadic_lip_error_bound, cubic_cap_poly,
    cubic_def_poly, poly_bounds_horner_recursive, poly_deriv_unit_bound, poly_rem_lip,
    poly_score_lip, poly_score_unit_defect_lip, poly_unit_bound, quad_cap_poly, quad_def_poly,
    score_comparison_text, score_modulus_at, score_slope, score_unit_defect_modulus_at,
};
use omega_codex_kernels::spine::information::ordered_field_calculus::rational;
use std::{collections::BTreeSet, path::Path, process::Command, sync::OnceLock, time::Duration};

const DIR: &str = "dag/derivations/09_information/f2_score_bounds";
const H: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/F2/ScoreBounds.lean",
    "ScoreBoundsMutant.lean",
);

const MUTANTS: &[Mutation] = &[
    (
        "product_modulus_missing_bg",
        "      (scaleModulus BG (boundedBy_nonneg hBG) w)",
        "      zeroModulus",
    ),
    (
        "product_modulus_missing_bf",
        "      (scaleModulus BF (boundedBy_nonneg hBF) v))",
        "      zeroModulus)",
    ),
    (
        "product_modulus_missing_cross_increment",
        "    (lipschitzModulus\n      (lipConst Bg w * lipConst Bh v)\n      (WitnessedDifference.ConstructiveOrderedField.mul_nonneg\n        (lipConst_nonneg hBg w) (lipConst_nonneg hBh v)))",
        "    zeroModulus",
    ),
    (
        "control_mul_wrong_product_rule",
        "    LinearControl (fun t => F t * G t) (fun t => g t * G t + F t * h t)",
        "    LinearControl (fun t => F t * G t) (fun t => g t * G t - F t * h t)",
    ),
    (
        "score_slope_wrong_sign",
        "def scoreSlope (C D g h : Point → R) (x : Point) : R :=\n  g x * (1 - D x) - C x * h x",
        "def scoreSlope (C D g h : Point → R) (x : Point) : R :=\n  g x * (1 - D x) + C x * h x",
    ),
    (
        "score_remainder_missing_cross_increment",
        "    remainder (score C D) (scoreSlope C D g h) x y =\n      remainder C g x y * (1 - D x) - C x * remainder D h x y -\n      increment C x y * increment D x y := by",
        "    remainder (score C D) (scoreSlope C D g h) x y =\n      remainder C g x y * (1 - D x) - C x * remainder D h x y := by",
    ),
    (
        "score_unit_defect_missing_upper_bound",
        "theorem boundedBy_one_sub_unit {D : Point → R}\n    (hD0 : ∀ x : Point, 0 ≤ D x) (hD1 : ∀ x : Point, D x ≤ 1) :",
        "theorem boundedBy_one_sub_unit {D : Point → R}\n    (hD0 : ∀ x : Point, 0 ≤ D x) (hD1 : ∀ _x : Point, (0 : R) ≤ 1) :",
    ),
    (
        "score_unit_defect_missing_lower_bound",
        "theorem boundedBy_one_sub_unit {D : Point → R}\n    (hD0 : ∀ x : Point, 0 ≤ D x) (hD1 : ∀ x : Point, D x ≤ 1) :",
        "theorem boundedBy_one_sub_unit {D : Point → R}\n    (hD0 : ∀ _x : Point, (0 : R) ≤ 1) (hD1 : ∀ x : Point, D x ≤ 1) :",
    ),
    (
        "interior_balance_wrong_side",
        "    {a : Point} (ha : 0 < a.val) (ha1 : a.val < 1) (hm : UnitMax (score C D) a) :\n    g a * (1 - D a) = C a * h a := by",
        "    {a : Point} (ha : 0 < a.val) (ha1 : a.val < 1) (hm : UnitMax (score C D) a) :\n    g a * (1 - D a) = -(C a * h a) := by",
    ),
    (
        "poly_unit_bound_missing_abs",
        "def polyUnitBound : List R → R\n  | [] => 0\n  | c :: cs => mag c + polyUnitBound cs",
        "def polyUnitBound : List R → R\n  | [] => 0\n  | c :: cs => c + polyUnitBound cs",
    ),
    (
        "poly_deriv_bound_missing_head_shift",
        "def polyDerivUnitBound : List R → R\n  | [] => 0\n  | _ :: cs => polyUnitBound cs + polyDerivUnitBound cs",
        "def polyDerivUnitBound : List R → R\n  | [] => 0\n  | _ :: cs => polyDerivUnitBound cs",
    ),
    (
        "poly_rem_lip_missing_doubling",
        "def polyRemLip : List R → R\n  | [] => 0\n  | _ :: cs => polyDerivUnitBound cs + (polyRemLip cs + polyRemLip cs)",
        "def polyRemLip : List R → R\n  | [] => 0\n  | _ :: cs => polyDerivUnitBound cs + polyRemLip cs",
    ),
    (
        "horner_cons_remainder_missing_increment",
        "theorem horner_cons_remainder (c : R) (cs : List R) (x y : Point) :\n    remainder (hornerCurve (c :: cs)) (hornerSlope (c :: cs)) x y =\n      (y.val - x.val) * increment (hornerCurve cs) x y +\n      x.val * remainder (hornerCurve cs) (hornerSlope cs) x y := by",
        "theorem horner_cons_remainder (c : R) (cs : List R) (x y : Point) :\n    remainder (hornerCurve (c :: cs)) (hornerSlope (c :: cs)) x y =\n      x.val * remainder (hornerCurve cs) (hornerSlope cs) x y := by",
    ),
    (
        "poly_score_lip_missing_one_plus_bd",
        "def polyScoreLip (csC csD : List R) : R :=\n  ((1 + polyUnitBound csD) * polyRemLip csC + polyUnitBound csC * polyRemLip csD) +",
        "def polyScoreLip (csC csD : List R) : R :=\n  (polyUnitBound csD * polyRemLip csC + polyUnitBound csC * polyRemLip csD) +",
    ),
    (
        "poly_score_unit_defect_lip_missing_cross",
        "def polyScoreUnitDefectLip (csC csD : List R) : R :=\n  (polyRemLip csC + polyUnitBound csC * polyRemLip csD) +\n  (polyDerivUnitBound csC + polyRemLip csC) * (polyDerivUnitBound csD + polyRemLip csD)",
        "def polyScoreUnitDefectLip (csC csD : List R) : R :=\n  (polyRemLip csC + polyUnitBound csC * polyRemLip csD)",
    ),
    (
        "quad_score_wrong_lip_constant",
        "    polyScoreUnitDefectLip quadCapCoeffs quadDefCoeffs = qLit 233 100 (by decide) := by",
        "    polyScoreUnitDefectLip quadCapCoeffs quadDefCoeffs = qLit 2 1 (by decide) := by",
    ),
    (
        "balanced_score_wrong_interior_value",
        "    balancedCapSlope midpoint * (1 - balancedDef midpoint) = qLit 27 64 (by decide) := by\n  refine",
        "    balancedCapSlope midpoint * (1 - balancedDef midpoint) = qLit 25 64 (by decide) := by\n  refine",
    ),
    (
        "cubic_score_wrong_rem_lip",
        "    polyRemLip cubicCapCoeffs = qLit 3 4 (by decide) ∧",
        "    polyRemLip cubicCapCoeffs = qLit 5 8 (by decide) ∧",
    ),
];

const REPLAY_MANIFEST: &str = "dag/v2/receipts/f2_replay_sources/v22/f2_score_bounds.json";
const ORACLE_SOURCE: &str = "fm/lean/ProofChecks/DerivationSources/N09Information/F2ScoreBounds/OracleSuffix.lean";

fn oracle_source(root: &std::path::Path) -> Result<String, String> {
    lggr_custody::read_verified_input(root, REPLAY_MANIFEST, ORACLE_SOURCE)
}

#[test]
fn canonical_oracle_selection_has_no_historical_fallback() {
    lggr_custody::assert_oracle_selection(
        oracle_source,
        REPLAY_MANIFEST,
        ORACLE_SOURCE,
        &format!("{DIR}/OracleSuffix.lean"),
    );
}

fn read(name: &str) -> String {
    std::fs::read_to_string(recorded_path(&repo_root(), std::path::Path::new(DIR).join(name)))
        .unwrap()
        .replace("\r\n", "\n")
}

fn receipt(name: &str, text: &str) {
    if std::env::var("OMEGA_F2_SCORE_RECORD").as_deref() == Ok("1") {
        std::fs::write(repo_root().join(DIR).join(name), text).unwrap();
    } else {
        assert_eq!(text, read(name), "{name}");
    }
}

fn command(program: &str, scratch: &Path) -> Command {
    let root = repo_root();
    let lean_path = std::env::join_paths([scratch, &root.join(".lake/build/lib/lean")]).unwrap();
    let mut c = Command::new(program);
    c.current_dir(&root)
        .env("LEAN_NUM_THREADS", "1")
        .env("LEAN_PATH", lean_path);
    c
}

static SHARED_DEPS: OnceLock<TempDir> = OnceLock::new();

fn deps_dir() -> &'static Path {
    &SHARED_DEPS
        .get_or_init(|| {
            let td = TempDir::new("f2-score-bounds-deps");
            let scratch = &td.0;
            let mut version = command("lean", scratch);
            version.arg("--version");
            let v = run_captured(version, Some(Duration::from_secs(30)));
            assert!(
                v.ok() && v.out.starts_with("Lean (version 4.33.0,"),
                "{}",
                v.out
            );
            let mut build = command("lake", scratch);
            build.args([
                "build",
                "WitnessedDifference.F2.DyadicSchedules",
                "WitnessedDifference.F2.MinimumPolynomial",
            ]);
            let b = run_captured(build, Some(Duration::from_secs(600)));
            assert!(b.ok(), "{}", b.out);
            td
        })
        .0
}

fn compile_with_deps(scratch: &Path, text: &str) -> Compiled {
    let dir = TempDir::new("f2-score-bounds-proof");
    let source = dir.0.join("ScoreBoundsCheck.lean");
    std::fs::write(&source, text).unwrap();
    let mut cmd = command("lean", scratch);
    cmd.arg(&source);
    run_captured(cmd, Some(Duration::from_secs(180)))
}

#[test]
fn source_custody_and_anchors() {
    H.assert_table_well_formed(MUTANTS);
    assert_eq!(MUTANTS.len(), 18);
    if std::env::var("OMEGA_F2_SCORE_RECORD").as_deref() == Ok("1") {
        return;
    }
    let m: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(
            repo_root()
                .join(REPLAY_MANIFEST),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        m["lggr_i_source_revision"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    assert_eq!(m["theorem_count"], 106);
    for flag in [
        "complete_f2_import",
        "lggr_deletion_eligible",
        "real_host_constructed",
        "completion_constructed",
    ] {
        assert_eq!(m[flag], false, "{flag}");
    }
    assert_eq!(m["score_linear_control_constructed"], true);
    assert_eq!(m["horner_linear_control_constructed"], true);

    let mut expected: BTreeSet<String> = [
        "atlas/archive/005_local_green_global_red_lggr/010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md",
        "code/rust/checks/checks_g07/tests/test_f2_score_bounds.rs",
        "code/rust/checks/checks_g09/lean_mutation.rs",
        "code/rust/checks/checks_g09/textscan.rs",
        "code/rust/checks/common/lib.rs",
        "code/rust/math/information_theory/information/f2_score_bounds.rs",
        "code/rust/math/information_theory/information/ordered_field_calculus.rs",
        "fm/lean/Math/WitnessedDifference/F2/DyadicSchedules.lean",
        "dag/derivations/09_information/f2_dyadic_schedules/sources.json",
        "fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean",
        "fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean",
        "fm/lean/Math/WitnessedDifference/F2/MinimumPolynomial.lean",
        "dag/derivations/09_information/f2_minimum_polynomial/sources.json",
        "lakefile.toml",
        "lean-toolchain",
        "dag/derivation_layout.tsv",
        "code/rust/math/directory_moves.tsv",
        "dag/derivations/lean_receipt_relocations.json",
        ORACLE_SOURCE,
        "code/rust/checks/checks_g09/tests/support/current_custody.rs",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    for name in [
        "ActivationScore",
        "AdditiveTensorCompletion",
        "ConstructiveOrderedField",
        "ConstructiveRationalHost",
        "DaggerObserverPairing",
        "DyadicPresentation",
        "FiniteHermitianization",
        "LocalCalculus",
    ] {
        expected.insert(format!("lean4/WitnessedDifference/{name}.lean"));
    }
    expected.insert("fm/lean/Math/WitnessedDifference/F2/ScoreBounds.lean".to_owned());
    for name in [
        "axioms.txt",
        "theorem_types.txt",
        "comparison.tsv",
    ] {
        expected.insert(format!("{DIR}/{name}"));
    }
    let inputs = m["inputs"].as_array().unwrap();
    let actual: BTreeSet<_> = inputs
        .iter()
        .map(|i| {
            i["path"].as_str().unwrap().to_owned()
        })
        .collect();
    assert_eq!(actual, expected, "complete declared source closure");
    assert_eq!(actual.len(), inputs.len(), "no duplicate inputs");
    for i in inputs {
        lggr_custody::check_bytes(&repo_root(), i);
    }
}

#[test]
fn exact_rust_score_bound_invariants() {
    for (cap, def, expected_ulip, expected_glip) in [
        (
            quad_cap_poly(),
            quad_def_poly(),
            rational(233, 100),
            rational(62, 25),
        ),
        (
            balanced_cap_poly(),
            balanced_def_poly(),
            rational(43, 16),
            rational(3, 1),
        ),
        (
            cubic_cap_poly(),
            cubic_def_poly(),
            rational(73, 16),
            rational(161, 32),
        ),
    ] {
        let (ub_c, db_c, rl_c) = poly_bounds_horner_recursive(&cap.0);
        let (ub_d, db_d, rl_d) = poly_bounds_horner_recursive(&def.0);
        assert_eq!(poly_unit_bound(&cap), ub_c);
        assert_eq!(poly_deriv_unit_bound(&cap), db_c);
        assert_eq!(poly_rem_lip(&cap), rl_c);
        assert_eq!(poly_unit_bound(&def), ub_d);
        assert_eq!(poly_deriv_unit_bound(&def), db_d);
        assert_eq!(poly_rem_lip(&def), rl_d);

        let ulip = poly_score_unit_defect_lip(&cap, &def);
        let glip = poly_score_lip(&cap, &def);
        assert_eq!(ulip, expected_ulip);
        assert_eq!(glip, expected_glip);
        assert!(ulip <= glip);

        let t = rational(1, 8);
        let umod = score_unit_defect_modulus_at(
            &ub_c,
            &db_c,
            &db_d,
            &rl_c,
            &rl_d,
            &(&rl_c * &t),
            &(&rl_d * &t),
            &t,
        )
        .unwrap();
        let gmod = score_modulus_at(
            &ub_c,
            &ub_d,
            &db_c,
            &db_d,
            &rl_c,
            &rl_d,
            &(&rl_c * &t),
            &(&rl_d * &t),
            &t,
        )
        .unwrap();
        assert_eq!(umod, &ulip * &t);
        assert_eq!(gmod, &glip * &t);

        let b0 = certified_dyadic_lip_error_bound(&ulip, &rational(0, 1), &rational(1, 1), 0);
        let b6 = certified_dyadic_lip_error_bound(&ulip, &rational(0, 1), &rational(1, 1), 6);
        assert_eq!(b6 * rational(64, 1), b0);
    }

    let mid = rational(1, 2);
    assert_eq!(
        score_slope(&balanced_cap_poly(), &balanced_def_poly(), &mid),
        rational(0, 1)
    );
    let text = score_comparison_text();
    assert_eq!(text.lines().count(), 643);
    receipt("comparison.tsv", &text);
}

#[test]
fn proof_receipt() {
    if !gate_on("f2_score_bounds_proof_receipt") {
        return;
    }
    let scratch = deps_dir();
    let original = H.original();
    let names: Vec<_> = original
        .lines()
        .filter_map(|l| l.strip_prefix("theorem "))
        .map(|l| {
            l.split(|c: char| c.is_whitespace() || c == '{' || c == '(' || c == ':')
                .next()
                .unwrap()
        })
        .collect();
    assert_eq!(names.len(), 106);
    let mut axioms = original.clone();
    let mut types = original.clone();
    for n in &names {
        axioms.push_str(&format!("\n#print axioms F2ScoreBounds.{n}\n"));
        types.push_str(&format!("\n#check F2ScoreBounds.{n}\n"));
    }
    let a = compile_with_deps(scratch, &axioms);
    assert!(a.ok(), "{}", a.out);
    assert_eq!(a.out.lines().count(), names.len());
    for line in a.out.lines() {
        if let Some((_, ax_list)) = line.split_once(" depends on axioms: [") {
            for axiom in ax_list.strip_suffix(']').unwrap().split(',').map(str::trim) {
                assert!(
                    matches!(axiom, "propext" | "Quot.sound"),
                    "unapproved axiom: {axiom}"
                );
            }
        } else {
            assert!(line.ends_with(" does not depend on any axioms"), "{line}");
        }
    }
    let t = compile_with_deps(scratch, &types);
    assert!(t.ok(), "{}", t.out);
    receipt("axioms.txt", &a.out.replace("\r\n", "\n"));
    receipt("theorem_types.txt", &t.out.replace("\r\n", "\n"));
}

#[test]
fn statement_mutations() {
    H.assert_table_well_formed(MUTANTS);
    if !gate_on("statement_mutations") {
        return;
    }
    let scratch = deps_dir();
    let original = H.original();
    let good = compile_with_deps(scratch, &original);
    assert!(good.ok() && good.out.trim().is_empty(), "{}", good.out);
    for (label, old, new) in MUTANTS {
        let bad = compile_with_deps(scratch, &original.replacen(old, new, 1));
        assert!(bad.code.is_some(), "{label}: inconclusive process failure");
        assert!(
            !bad.ok() && bad.out.contains("error"),
            "{label}: {}",
            bad.out
        );
    }
}

#[test]
fn lean_oracle_replay_and_corruptions() {
    let text = score_comparison_text();
    receipt("comparison.tsv", &text);
    if !gate_on("f2_score_bounds_oracle") {
        return;
    }
    let scratch = deps_dir();
    let run_dir = TempDir::new("f2-score-bounds-oracle");
    let oracle_src = run_dir.0.join("ScoreBoundsOracle.lean");
    let combined = format!("{}\n{}", H.original(), oracle_source(&repo_root()).expect("verified canonical oracle"));
    std::fs::write(&oracle_src, combined).unwrap();

    let table_path = run_dir.0.join("comparison.tsv");
    let run_table = |data: &str| -> Compiled {
        std::fs::write(&table_path, data).unwrap();
        let mut cmd = command("lean", scratch);
        cmd.arg("--run").arg(&oracle_src).arg(&table_path);
        run_captured(cmd, Some(Duration::from_secs(180)))
    };

    let ok = run_table(&text);
    assert!(ok.ok(), "{}", ok.out);
    assert_eq!(
        ok.out.trim(),
        "F2 SCORE BOUNDS VERIFIED: 643 rows; Horner bounds, score remainders, dyadic sums and oriented reversals"
    );

    let rows: Vec<String> = text.lines().map(str::to_owned).collect();
    assert_eq!(rows.len(), 643);
    let mut corruptions: Vec<(&str, String)> = Vec::new();
    let alter_col = |row_idx: usize, col_idx: usize, val: &str| -> String {
        let mut copy = rows.clone();
        let mut cols: Vec<String> = copy[row_idx].split(' ').map(str::to_owned).collect();
        cols[col_idx] = val.to_owned();
        copy[row_idx] = cols.join(" ");
        copy.join("\n") + "\n"
    };

    // Row 0..121: H len code ub db rl vm sm rem bnd
    // Row 50 is len=4 (cubic), Row 121..313: P ic id sid sx sy slx srem glip gbnd
    // Row 313..418: S sc iv n inc dsum rsum err ubnd gbnd
    // Row 418..643: R sc ix iy n inc oxy oyx err ubnd
    for (label, row_idx, col_idx, bad_val) in [
        ("h_bad_tag", 0, 0, "X"),
        ("h_bad_code", 10, 2, "999"),
        ("h_bad_unit_bound", 50, 3, "999/1"),
        ("h_bad_deriv_bound", 50, 4, "999/1"),
        ("h_bad_rem_lip", 50, 5, "999/1"),
        ("h_bad_val_mid", 50, 6, "999/1"),
        ("h_bad_slope_mid", 50, 7, "999/1"),
        ("h_bad_rem", 50, 8, "999/1"),
        ("h_bad_bound", 50, 9, "0/1"),
        ("p_bad_score_x", 150, 4, "999/1"),
        ("p_bad_score_y", 150, 5, "999/1"),
        ("p_bad_score_slope", 150, 6, "999/1"),
        ("p_bad_score_rem", 150, 7, "999/1"),
        ("p_bad_gen_lip", 150, 8, "0/1"),
        ("s_bad_inc", 315, 4, "999/1"),
        ("s_bad_dsum", 315, 5, "999/1"),
        ("s_bad_rsum", 315, 6, "999/1"),
        ("s_bad_ubnd", 315, 8, "0/1"),
        ("r_bad_inc", 425, 5, "999/1"),
        ("r_bad_oxy", 425, 6, "999/1"),
        ("r_bad_oyx_sign", 425, 7, "46441/204800"),
        ("r_bad_ubnd", 425, 9, "0/1"),
        ("noncanonical_fraction", 50, 3, "2/4"),
        ("zero_denominator", 50, 3, "1/0"),
    ] {
        corruptions.push((label, alter_col(row_idx, col_idx, bad_val)));
    }
    corruptions.push(("truncated_row", rows[..642].join("\n") + "\n"));
    let mut swapped = rows.clone();
    swapped.swap(0, 1);
    corruptions.push(("swapped_order", swapped.join("\n") + "\n"));
    corruptions.push(("missing_final_newline", text.trim_end().to_owned()));
    assert_eq!(corruptions.len(), 27);

    for (label, bad_text) in corruptions {
        let res = run_table(&bad_text);
        assert!(
            res.code.is_some() && !res.ok() && res.out.contains("f2-score-bounds:"),
            "{label}: {}",
            res.out
        );
    }
}
