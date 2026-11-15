//! Checked minimum and Horner addendum with the original exact rational table.
use checks_g09::lean_mutation::{Compiled, TempDir, run_captured};
use codex_check_common::{repo_root, sha256_hex};
use omega_codex_kernels::spine::information::ordered_field_calculus::comparison_text;
use std::{env, fs, path::Path, process::Command, time::Duration};

const DIR: &str = "dag/derivations/09_information/f2_minimum_polynomial";
const INTERVAL: &str = "dag/derivations/09_information/f2_interval_domain/IntervalDomain";
const MODULE: &str = "F2MinimumPolynomial";
const THEOREMS: &[&str] = &[
    "local_min_deriv_zero",
    "interior_min_deriv_zero",
    "polynomial_derivative",
    "boundary_minimum_nonstationary",
];
const LEAN_LIMIT: Duration = Duration::from_secs(120);

fn lean(scratch: &Path, args: &[&str]) -> Compiled {
    let root = repo_root();
    let path = env::join_paths([scratch, &root.join(".lake/build/lib/lean")]).unwrap();
    let mut command = Command::new("lean");
    command.args(args).env("LEAN_PATH", path).current_dir(root);
    run_captured(command, Some(LEAN_LIMIT))
}

#[test]
fn source_custody() {
    let root = repo_root();
    let bytes = fs::read(root.join(DIR).join("sources.json")).unwrap();
    assert_eq!(
        sha256_hex(&bytes),
        "5e13d10b563804acd91952e3343aaee3594da27df29407c897cb7dba3840b5fe"
    );
    let manifest: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        manifest["reviewed_head"],
        "a48036df15ec7a52f4e973450305e30f0f8d9656"
    );
    assert_eq!(manifest["complete_f2_import"], false);
    assert_eq!(manifest["lggr_deletion_eligible"], false);
    for entry in manifest["inputs"].as_array().unwrap() {
        let path = entry["path"].as_str().unwrap();
        assert_eq!(
            sha256_hex(&fs::read(root.join(path)).unwrap()),
            entry["sha256"].as_str().unwrap(),
            "{path}"
        );
    }
}

#[test]
fn proofs_and_ordered_rational_replay() {
    let root = repo_root();
    let scratch = TempDir::new("omega-f2-minimum-polynomial");
    let dir = &scratch.0;
    let mut command = Command::new("lake");
    command
        .args(["build", "WitnessedDifference.ActivationScore"])
        .current_dir(&root);
    let base = run_captured(command, Some(LEAN_LIMIT));
    assert!(base.ok(), "{}", base.out);

    let interval = dir.join(format!("{INTERVAL}.olean"));
    fs::create_dir_all(interval.parent().unwrap()).unwrap();
    let checked = lean(
        dir,
        &[
            "--root=.",
            "-o",
            interval.to_str().unwrap(),
            &format!("{INTERVAL}.lean"),
        ],
    );
    assert!(checked.ok(), "{}", checked.out);

    let source = root.join(DIR).join("MinimumPolynomial.lean");
    let proof = dir.join(DIR).join("MinimumPolynomial.olean");
    fs::create_dir_all(proof.parent().unwrap()).unwrap();
    let checked = lean(
        dir,
        &[
            "--root=.",
            "-o",
            proof.to_str().unwrap(),
            source.to_str().unwrap(),
        ],
    );
    assert!(checked.ok(), "{}", checked.out);
    let reports = THEOREMS
        .iter()
        .map(|name| format!("'{MODULE}.{name}' depends on axioms: [propext, Quot.sound]"))
        .collect::<Vec<_>>();
    assert_eq!(checked.out.lines().collect::<Vec<_>>(), reports);
    let receipt: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join(DIR).join("lean.json")).unwrap()).unwrap();
    assert_eq!(receipt["theorems_checked"], THEOREMS.len());
    assert_eq!(
        receipt["source_sha256"],
        sha256_hex(&fs::read(&source).unwrap())
    );
    for name in THEOREMS {
        assert_eq!(
            receipt["dependencies"][format!("{MODULE}.{name}")],
            serde_json::json!(["propext", "Quot.sound"])
        );
    }
    let original = fs::read_to_string(&source).unwrap();
    for (old, new) in [
        ("(ha : 0 < a.val)", "(ha : 0 ≤ a.val)"),
        (
            "a (polynomialDerivative cs a) := by",
            "a (polynomialDerivative cs a + 1) := by",
        ),
    ] {
        assert_eq!(original.matches(old).count(), 1);
        let mutant = dir.join("Changed.lean");
        fs::write(&mutant, original.replacen(old, new, 1)).unwrap();
        let result = lean(dir, &[mutant.to_str().unwrap()]);
        assert!(
            result.code.is_some() && !result.ok() && result.out.contains("error"),
            "{}",
            result.out
        );
    }

    let text = comparison_text();
    let saved = fs::read_to_string(root.join(DIR).join("comparison.tsv")).unwrap();
    assert_eq!(text, saved.replace("\r\n", "\n"));
    let table = dir.join("comparison.tsv");
    let run = |data: &str| {
        fs::write(&table, data).unwrap();
        lean(
            dir,
            &[
                "--run",
                &format!("{DIR}/Oracle.lean"),
                table.to_str().unwrap(),
            ],
        )
    };
    let result = run(&text);
    assert!(result.ok(), "{}", result.out);
    assert_eq!(
        result.out.trim(),
        "ORDERED CALCULUS VERIFIED: 1440 polynomial quotient rows and 729 product rows"
    );
    let rows: Vec<_> = text.lines().map(str::to_owned).collect();
    let mut bads = Vec::new();
    for (label, row, col, bad) in [
        ("identity", 0, 1, "99"),
        ("value", 0, 5, "999/1"),
        ("derivative", 0, 6, "999/1"),
        ("quotient", 0, 7, "999/1"),
        ("error", 0, 8, "999/1"),
        ("product", 1440, 4, "999/1"),
        ("product_rule", 1440, 5, "999/1"),
        ("noncanonical", 0, 5, "0/2"),
        ("zero_denominator", 0, 5, "0/0"),
    ] {
        let mut altered = rows.clone();
        let mut t: Vec<_> = altered[row].split(' ').map(str::to_owned).collect();
        t[col] = bad.into();
        altered[row] = t.join(" ");
        bads.push((label, altered.join("\n") + "\n"));
    }
    bads.push(("missing_row", rows[..2168].join("\n") + "\n"));
    let mut swapped = rows.clone();
    swapped.swap(0, 1);
    bads.push(("ordering", swapped.join("\n") + "\n"));
    let mut duplicate = rows.clone();
    duplicate[1] = duplicate[0].clone();
    bads.push(("duplicate", duplicate.join("\n") + "\n"));
    bads.push(("missing_final_newline", text.trim_end().to_owned()));
    assert_eq!(bads.len(), 13);
    for (label, bad) in bads {
        let result = run(&bad);
        assert!(
            result.code.is_some() && !result.ok() && result.out.contains("ordered-calculus:"),
            "{label}: {}",
            result.out
        );
    }
}
