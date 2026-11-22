//! E1 exact definitions, denominator boundaries and preservation checks.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIMetricDefinitions"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIMetricDefinitions.lean",
        "LggrE1Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    (
        "source_pgd_orientation",
        "def isPGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == 1",
        "def isPGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == -1",
    ),
    (
        "lpr_wrong_numerator",
        "⟨n, countRate (cnt loc ts) n, countRate (cnt gpass ts) n,",
        "⟨n, countRate (cnt gpass ts) n, countRate (cnt gpass ts) n,",
    ),
    (
        "egd_uses_signed_difference",
        "countRate (cnt ngd ts + cnt pgd ts) n⟩",
        "countRate (cnt ngd ts - cnt pgd ts) n⟩",
    ),
    (
        "conditional_wrong_denominator",
        "if cnt loc ts = 0 then none else some (countRate (cnt ngd ts) (cnt loc ts))",
        "if cnt loc ts = 0 then none else some (countRate (cnt ngd ts) ts.length)",
    ),
    (
        "rke_sum_instead_of_difference",
        "qAbs (direct-composed)",
        "qAbs (direct+composed)",
    ),
    (
        "normalizes_by_composed",
        "else some (rke direct composed / (direct + epsilon))",
        "else some (rke direct composed / (composed + epsilon))",
    ),
    (
        "drop_epsilon_from_zero_guard",
        "if direct + epsilon = 0 then none",
        "if direct = 0 then none",
    ),
    (
        "reverse_mode_guard",
        "if a.mode ≠ b.mode then none",
        "if a.mode = b.mode then none",
    ),
    (
        "change_published_default_epsilon",
        "def defaultEpsilon : Q := 1 / 1000000000000",
        "def defaultEpsilon : Q := 1 / 1000000",
    ),
];
#[test]
fn e1_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e1_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e1_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e1_source_correspondence_and_custody() {
    let root = repo_root();
    let manifest: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_metric_definitions_source_custody.json"),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        manifest["source_commit"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    let norm = |p: &str| {
        std::fs::read_to_string(recorded_path(&root, p))
            .unwrap()
            .replace("\r\n", "\n")
    };
    for p in manifest["preserved_files"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, p["destination"].as_str().unwrap())).unwrap()),
            p["sha256"].as_str().unwrap()
        );
    }
    let mut copied = String::new();
    for r in manifest["source_definition_ranges"].as_array().unwrap() {
        let text = norm(r["source"].as_str().unwrap());
        let start = text.find(r["start"].as_str().unwrap()).unwrap();
        let end = text[start..].find(r["end"].as_str().unwrap()).unwrap() + start;
        copied += &text[start..end];
    }
    let target = norm("lean4/WitnessedDifference/LggrIMetricDefinitions.lean");
    assert_eq!(
        copied.trim(),
        target[target.find("def isNGD").unwrap()..target.find("end Source").unwrap()].trim()
    );
    let source_root=norm("lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean");
    let statement = |s: &str| {
        let tail = &s[s.find("theorem E1_ngd_pgd_zdr_partition").unwrap()..];
        tail[..tail.find(":=").unwrap()]
            .replace("Source.", "")
            .split_whitespace()
            .collect::<String>()
    };
    assert_eq!(statement(&source_root), statement(&target));
    for list in ["checked_inputs", "remote_source_matches"] {
        for p in manifest[list].as_array().unwrap() {
            assert_eq!(
                sha256_hex(norm(p["path"].as_str().unwrap()).as_bytes()),
                p["sha256_lf"].as_str().unwrap()
            );
        }
    }
    for p in manifest["source_excerpts"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(norm(p["destination"].as_str().unwrap()).as_bytes()),
            p["sha256_lf"].as_str().unwrap()
        );
    }
    let old = &manifest["earlier_omega_root"];
    assert_eq!(
        sha256_hex(&std::fs::read(recorded_path(&root, old["path"].as_str().unwrap())).unwrap()),
        old["sha256"].as_str().unwrap()
    );
    assert!(target.contains("have h := defect_kinds_partition_length (samples.map toOmega)"));
    assert!(target.contains("rw [egd_eq_ngd_add_pgd]"));
    assert!(target.contains("global_minus_local_eq_sumDelta s.traces"));
    assert!(!target.contains("import Init.Data.Rat"));
    assert_eq!(manifest["lggr_deletion_eligible"], false);
}
