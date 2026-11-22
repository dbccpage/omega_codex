//! Exact E13 custody, original elaboration and false-statement controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIPacketInsufficiency"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIPacketInsufficiency.lean",
        "LggrE13Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("dashboard_does_not_force_unequal_packets", "theorem diagnostic_dashboard_zero_implies_defect_packet_eq\n    {x y : EvalTriple}\n    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :\n    defectPacket x = defectPacket y :=\n  defect_packet_invariant_on_diagnostic_dashboard x y hxy", "theorem diagnostic_dashboard_zero_implies_defect_packet_eq\n    {x y : EvalTriple}\n    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :\n    defectPacket x ≠ defectPacket y :=\n  defect_packet_invariant_on_diagnostic_dashboard x y hxy"),
    ("packet_collision_is_not_diagnostic_equality", "theorem defect_packet_eq_does_not_imply_diagnostic_dashboard_zero :\n    ∃ x y : EvalTriple,\n      defectPacket x = defectPacket y ∧\n        ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  refine ⟨allGreenTriple, localRedGlobalRedTriple, ?_, ?_⟩\n  · rfl\n  · change ¬ (sameDiagnosticDashboardDiff allGreenTriple localRedGlobalRedTriple = true)\n    decide", "theorem defect_packet_eq_does_not_imply_diagnostic_dashboard_zero :\n    ∀ x y : EvalTriple,\n      defectPacket x = defectPacket y ∧\n        ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  refine ⟨allGreenTriple, localRedGlobalRedTriple, ?_, ?_⟩\n  · rfl\n  · change ¬ (sameDiagnosticDashboardDiff allGreenTriple localRedGlobalRedTriple = true)\n    decide"),
    ("named_local_inequality", "theorem same_defect_packet_can_have_different_local_and_global_verdicts :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n      isLocalGreenTriple allGreenTriple ≠\n        isLocalGreenTriple localRedGlobalRedTriple ∧\n      isGlobalGreenTriple allGreenTriple ≠\n        isGlobalGreenTriple localRedGlobalRedTriple := by\n  decide", "theorem same_defect_packet_can_have_different_local_and_global_verdicts :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n      isLocalGreenTriple allGreenTriple =\n        isLocalGreenTriple localRedGlobalRedTriple ∧\n      isGlobalGreenTriple allGreenTriple ≠\n        isGlobalGreenTriple localRedGlobalRedTriple := by\n  decide"),
    ("named_global_inequality", "theorem same_defect_packet_can_have_different_local_and_global_verdicts :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n      isLocalGreenTriple allGreenTriple ≠\n        isLocalGreenTriple localRedGlobalRedTriple ∧\n      isGlobalGreenTriple allGreenTriple ≠\n        isGlobalGreenTriple localRedGlobalRedTriple := by\n  decide", "theorem same_defect_packet_can_have_different_local_and_global_verdicts :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n      isLocalGreenTriple allGreenTriple ≠\n        isLocalGreenTriple localRedGlobalRedTriple ∧\n      isGlobalGreenTriple allGreenTriple =\n        isGlobalGreenTriple localRedGlobalRedTriple := by\n  decide"),
    ("existential_local_collision", "theorem defect_packet_does_not_determine_local_pass_count :\n    ∃ x y : EvalTriple,\n      defectPacket x = defectPacket y ∧\n        isLocalGreenTriple x ≠ isLocalGreenTriple y := by\n  exact\n    ⟨allGreenTriple,\n      localRedGlobalRedTriple,\n      by decide,\n      by decide⟩", "theorem defect_packet_does_not_determine_local_pass_count :\n    ∀ x y : EvalTriple,\n      defectPacket x = defectPacket y ∧\n        isLocalGreenTriple x ≠ isLocalGreenTriple y := by\n  exact\n    ⟨allGreenTriple,\n      localRedGlobalRedTriple,\n      by decide,\n      by decide⟩"),
    ("existential_global_collision", "theorem defect_packet_does_not_determine_global_verdict :\n    ∃ x y : EvalTriple,\n      defectPacket x = defectPacket y ∧\n        isGlobalGreenTriple x ≠ isGlobalGreenTriple y := by\n  exact\n    ⟨allGreenTriple,\n      localRedGlobalRedTriple,\n      by decide,\n      by decide⟩", "theorem defect_packet_does_not_determine_global_verdict :\n    ∀ x y : EvalTriple,\n      defectPacket x = defectPacket y ∧\n        isGlobalGreenTriple x ≠ isGlobalGreenTriple y := by\n  exact\n    ⟨allGreenTriple,\n      localRedGlobalRedTriple,\n      by decide,\n      by decide⟩"),
    ("root_packet_equality", "theorem E13_defect_packet_non_sufficiency :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧\n    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=\n  same_defect_packet_can_have_different_local_and_global_verdicts", "theorem E13_defect_packet_non_sufficiency :\n    defectPacket allGreenTriple ≠ defectPacket localRedGlobalRedTriple ∧\n    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧\n    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=\n  same_defect_packet_can_have_different_local_and_global_verdicts"),
    ("root_local_inequality", "theorem E13_defect_packet_non_sufficiency :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧\n    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=\n  same_defect_packet_can_have_different_local_and_global_verdicts", "theorem E13_defect_packet_non_sufficiency :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n    isLocalGreenTriple allGreenTriple = isLocalGreenTriple localRedGlobalRedTriple ∧\n    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=\n  same_defect_packet_can_have_different_local_and_global_verdicts"),
    ("root_global_inequality", "theorem E13_defect_packet_non_sufficiency :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧\n    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=\n  same_defect_packet_can_have_different_local_and_global_verdicts", "theorem E13_defect_packet_non_sufficiency :\n    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧\n    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧\n    isGlobalGreenTriple allGreenTriple = isGlobalGreenTriple localRedGlobalRedTriple :=\n  same_defect_packet_can_have_different_local_and_global_verdicts"),
    ("full_packet_delta_bridge", "theorem omega_packet_eq_iff_delta_eq (x y : EvaluatorGluingDefect.EvalTriple) :\n    omegaPacket x = omegaPacket y ↔ EvaluatorGluingDefect.delta x = EvaluatorGluingDefect.delta y := by\n  constructor\n  · intro h; exact congrArg DefectPacket.delta h\n  · rcases x with ⟨a,b,c⟩\n    rcases y with ⟨d,e,f⟩\n    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide", "theorem omega_packet_eq_iff_delta_eq (x y : EvaluatorGluingDefect.EvalTriple) :\n    omegaPacket x = omegaPacket y ↔ EvaluatorGluingDefect.delta x ≠ EvaluatorGluingDefect.delta y := by\n  constructor\n  · intro h; exact congrArg DefectPacket.delta h\n  · rcases x with ⟨a,b,c⟩\n    rcases y with ⟨d,e,f⟩\n    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide"),
    ("kind_bridge", "theorem source_packet_eq_iff_omega_kind (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔\n      EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by\n  rw [source_packet, source_packet, omega_packet_eq_iff_delta_eq]\n  exact (EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).symm", "theorem source_packet_eq_iff_omega_kind (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔\n      EvaluatorGluingDefect.kindOf (toOmega x) ≠ EvaluatorGluingDefect.kindOf (toOmega y) := by\n  rw [source_packet, source_packet, omega_packet_eq_iff_delta_eq]\n  exact (EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).symm"),
    ("source_local_no_factor", "theorem source_local_no_factor :\n    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvalTriple, F (defectPacket x) = isLocalGreenTriple x := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hl⟩ := defect_packet_does_not_determine_local_pass_count\n  exact hl ((hF x).symm.trans ((congrArg F hp).trans (hF y)))", "theorem source_local_no_factor :\n    ∃ F : DefectPacket → Bool, ∀ x : EvalTriple, F (defectPacket x) = isLocalGreenTriple x := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hl⟩ := defect_packet_does_not_determine_local_pass_count\n  exact hl ((hF x).symm.trans ((congrArg F hp).trans (hF y)))"),
    ("source_global_no_factor", "theorem source_global_no_factor :\n    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvalTriple, F (defectPacket x) = isGlobalGreenTriple x := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hg⟩ := defect_packet_does_not_determine_global_verdict\n  exact hg ((hF x).symm.trans ((congrArg F hp).trans (hF y)))", "theorem source_global_no_factor :\n    ∃ F : DefectPacket → Bool, ∀ x : EvalTriple, F (defectPacket x) = isGlobalGreenTriple x := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hg⟩ := defect_packet_does_not_determine_global_verdict\n  exact hg ((hF x).symm.trans ((congrArg F hp).trans (hF y)))"),
    ("omega_local_no_factor", "theorem omega_local_no_factor :\n    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvaluatorGluingDefect.EvalTriple, F (omegaPacket x) = EvaluatorGluingDefect.loc x := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hl⟩ := omega_packet_not_determine_local\n  exact hl ((hF x).symm.trans ((congrArg F hp).trans (hF y)))", "theorem omega_local_no_factor :\n    ∃ F : DefectPacket → Bool, ∀ x : EvaluatorGluingDefect.EvalTriple, F (omegaPacket x) = EvaluatorGluingDefect.loc x := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hl⟩ := omega_packet_not_determine_local\n  exact hl ((hF x).symm.trans ((congrArg F hp).trans (hF y)))"),
    ("omega_global_no_factor", "theorem omega_global_no_factor :\n    ¬ ∃ F : DefectPacket → Bool, ∀ x : EvaluatorGluingDefect.EvalTriple, F (omegaPacket x) = x.eg := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hg⟩ := omega_packet_not_determine_global\n  exact hg ((hF x).symm.trans ((congrArg F hp).trans (hF y)))", "theorem omega_global_no_factor :\n    ∃ F : DefectPacket → Bool, ∀ x : EvaluatorGluingDefect.EvalTriple, F (omegaPacket x) = x.eg := by\n  intro ⟨F,hF⟩\n  obtain ⟨x,y,hp,hg⟩ := omega_packet_not_determine_global\n  exact hg ((hF x).symm.trans ((congrArg F hp).trans (hF y)))"),
    ("wrong_red_witness", "def localRedGlobalRedTriple : EvalTriple :=\n  { e1 := false, e2 := false, eg := false }", "def localRedGlobalRedTriple : EvalTriple :=\n  { e1 := false, e2 := false, eg := true }"),
];
#[test]
fn e13_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e13_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e13_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e13_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_packet_insufficiency_source_custody.json"),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        m["source_commit"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    let norm = |p: &str| {
        std::fs::read_to_string(recorded_path(&root, p))
            .unwrap()
            .replace("\r\n", "\n")
    };
    for p in m["preserved_files"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, p["destination"].as_str().unwrap())).unwrap()),
            p["sha256"].as_str().unwrap()
        );
    }
    let target = norm("lean4/WitnessedDifference/LggrIPacketInsufficiency.lean");
    for b in m["reused_source_blocks"].as_array().unwrap() {
        let s = b["text_lf"].as_str().unwrap();
        assert_eq!(sha256_hex(s.as_bytes()), b["sha256_lf"].as_str().unwrap());
        assert!(norm(b["source_destination"].as_str().unwrap()).contains(s));
        assert!(target.contains(s));
    }
    for key in [
        "checked_inputs",
        "remote_source_matches",
        "bridge_source_matches",
    ] {
        for p in m[key].as_array().unwrap() {
            assert_eq!(
                sha256_hex(norm(p["path"].as_str().unwrap()).as_bytes()),
                p["sha256_lf"].as_str().unwrap()
            );
        }
    }
    let old = &m["earlier_omega_root"];
    assert_eq!(
        sha256_hex(&std::fs::read(recorded_path(&root, old["path"].as_str().unwrap())).unwrap()),
        old["sha256"].as_str().unwrap()
    );
    for proof in [
        "EvaluatorGluingDefect.delta_not_determine_local",
        "EvaluatorGluingDefect.delta_not_determine_global",
        "EvaluatorGluingDefect.kind_eq_iff_delta_eq",
    ] {
        assert!(target.contains(proof));
    }
    for a in m["adapted_source_declarations"].as_array().unwrap() {
        let original = a["original_text_lf"].as_str().unwrap();
        let replacement = a["replacement_text_lf"].as_str().unwrap();
        let statement = a["statement_lf"].as_str().unwrap();
        assert_eq!(
            sha256_hex(original.as_bytes()),
            a["original_sha256_lf"].as_str().unwrap()
        );
        assert!(norm(a["source_destination"].as_str().unwrap()).contains(original));
        assert!(norm(a["audit_replay"]["source"].as_str().unwrap()).contains(original));
        assert!(target.contains(replacement));
        assert_eq!(original.split(":=").next().unwrap().trim_end(), statement);
        assert_eq!(
            replacement.split(":=").next().unwrap().trim_end(),
            statement
        );
    }
    let audit = &m["archived_source_audit"];
    let full = audit["full_leaf_text_lf"].as_str().unwrap();
    assert_eq!(
        sha256_hex(full.as_bytes()),
        audit["full_leaf_sha256_lf"].as_str().unwrap()
    );
    assert!(norm(audit["source_destination"].as_str().unwrap()).contains(full));
    assert!(norm(audit["replay_source"].as_str().unwrap()).contains(full));
    for fixture in m["comparison_fixtures"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, fixture["path"].as_str().unwrap())).unwrap()),
            fixture["sha256_raw"].as_str().unwrap()
        );
    }
    let receipt: serde_json::Value = serde_json::from_slice(
        &std::fs::read(root.join("dag/derivations/09_information/der_9117/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 16);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
