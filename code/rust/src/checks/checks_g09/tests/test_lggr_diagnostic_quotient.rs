//! E12 exact source, constructive replacements, quotient correspondence and mutation custody.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIDiagnosticQuotient"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIDiagnosticQuotient.lean",
        "LggrE12Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("diagnostic_or", "theorem diagnostic_dashboard_zero_iff_same_local_and_global\n    (x y : EvalTriple) :\n    diagnosticDashboardPrimitiveDifference.ZeroRel x y ↔\n      isLocalGreenTriple x = isLocalGreenTriple y ∧\n        isGlobalGreenTriple x = isGlobalGreenTriple y := by\n  change sameDiagnosticDashboardDiff x y = true ↔ _\n  rcases x with ⟨x1, x2, xg⟩\n  rcases y with ⟨y1, y2, yg⟩\n  cases x1 <;> cases x2 <;> cases xg <;>\n    cases y1 <;> cases y2 <;> cases yg <;> decide", "theorem diagnostic_dashboard_zero_iff_same_local_and_global\n    (x y : EvalTriple) :\n    diagnosticDashboardPrimitiveDifference.ZeroRel x y ↔\n      isLocalGreenTriple x = isLocalGreenTriple y ∨\n        isGlobalGreenTriple x = isGlobalGreenTriple y := by\n  change sameDiagnosticDashboardDiff x y = true ↔ _\n  rcases x with ⟨x1, x2, xg⟩\n  rcases y with ⟨y1, y2, yg⟩\n  cases x1 <;> cases x2 <;> cases xg <;>\n    cases y1 <;> cases y2 <;> cases yg <;> decide"),
    ("refinement_not_identity", "theorem diagnostic_dashboard_refines_local_dashboard\n    {x y : EvalTriple}\n    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :\n    localDashboardPrimitiveDifference.ZeroRel x y := by\n  revert hxy\n  change sameDiagnosticDashboardDiff x y = true → sameLocalGreenDiff x y = true\n  rcases x with ⟨x1, x2, xg⟩\n  rcases y with ⟨y1, y2, yg⟩\n  cases x1 <;> cases x2 <;> cases xg <;>\n    cases y1 <;> cases y2 <;> cases yg <;> decide", "theorem diagnostic_dashboard_refines_local_dashboard\n    {x y : EvalTriple}\n    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :\n    x = y := by\n  revert hxy\n  change sameDiagnosticDashboardDiff x y = true → sameLocalGreenDiff x y = true\n  rcases x with ⟨x1, x2, xg⟩\n  rcases y with ⟨y1, y2, yg⟩\n  cases x1 <;> cases x2 <;> cases xg <;>\n    cases y1 <;> cases y2 <;> cases yg <;> decide"),
    ("separation_removed", "theorem diagnostic_dashboard_separates_all_green_and_lggr :\n    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by\n  change ¬ (sameDiagnosticDashboardDiff allGreenTriple lggrTriple = true)\n  decide", "theorem diagnostic_dashboard_separates_all_green_and_lggr :\n    diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by\n  change ¬ (sameDiagnosticDashboardDiff allGreenTriple lggrTriple = true)\n  decide"),
    ("coarse_packet_not_congruent", "theorem defect_packet_invariant_on_diagnostic_dashboard :\n    OmegaCore.PrimitiveDifference.InvariantCongruent\n      diagnosticDashboardPrimitiveDifference defectPacket := by\n  intro x y\n  change sameDiagnosticDashboardDiff x y = true → _\n  rcases x with ⟨x1, x2, xg⟩\n  rcases y with ⟨y1, y2, yg⟩\n  cases x1 <;> cases x2 <;> cases xg <;>\n    cases y1 <;> cases y2 <;> cases yg <;> decide", "theorem defect_packet_invariant_on_diagnostic_dashboard :\n    OmegaCore.PrimitiveDifference.InvariantCongruent\n      localDashboardPrimitiveDifference defectPacket := by\n  intro x y\n  change sameDiagnosticDashboardDiff x y = true → _\n  rcases x with ⟨x1, x2, xg⟩\n  rcases y with ⟨y1, y2, yg⟩\n  cases x1 <;> cases x2 <;> cases xg <;>\n    cases y1 <;> cases y2 <;> cases yg <;> decide"),
    ("coarse_quotient_not_sufficient", "theorem defect_packet_factors_through_diagnostic_dashboard_quotient :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectPacket,\n      ∀ x : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectPacket x := by\n  exact\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectPacket).2\n      defect_packet_invariant_on_diagnostic_dashboard", "theorem defect_packet_factors_through_diagnostic_dashboard_quotient :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            localDashboardPrimitiveDifference → DefectPacket,\n      ∀ x : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              localDashboardPrimitiveDifference x) =\n          defectPacket x := by\n  exact\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      localDashboardPrimitiveDifference defectPacket).2\n      defect_packet_invariant_on_diagnostic_dashboard"),
    ("root_coarse_quotient", "theorem E12_diagnostic_dashboard_factors :\n    ∃ F : diagnosticDashboardPrimitiveDifference.ResidualQuotient → DefectPacket,\n      ∀ t : EvalTriple, F (diagnosticDashboardPrimitiveDifference.classOf t) = defectPacket t :=\n  defect_packet_factors_through_diagnostic_dashboard_quotient", "theorem E12_diagnostic_dashboard_factors :\n    ∃ F : localDashboardPrimitiveDifference.ResidualQuotient → DefectPacket,\n      ∀ t : EvalTriple, F (localDashboardPrimitiveDifference.classOf t) = defectPacket t :=\n  defect_packet_factors_through_diagnostic_dashboard_quotient"),
    ("criterion_not_negated", "theorem invariantFactor_exists_iff_invariantCongruent\n    (P : PrimitiveDifference α β) (φ : α → γ) :\n    (∃ F : P.ResidualQuotient → γ,\n        ∀ x : α, F (P.classOf x) = φ x)\n      ↔ P.InvariantCongruent φ :=\n  OmegaCodex.ZeroEquivalence.unary_descends_iff (zeroSetoid P) φ", "theorem invariantFactor_exists_iff_invariantCongruent\n    (P : PrimitiveDifference α β) (φ : α → γ) :\n    (∃ F : P.ResidualQuotient → γ,\n        ∀ x : α, F (P.classOf x) = φ x)\n      ↔ ¬ P.InvariantCongruent φ :=\n  OmegaCodex.ZeroEquivalence.unary_descends_iff (zeroSetoid P) φ"),
    ("wrong_source_map", "theorem source_packet (t : EvalTriple) : defectPacket t = omegaPacket (toOmega t) := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> rfl", "theorem source_packet (t : EvalTriple) : defectPacket t = omegaPacket (toOmega ⟨t.e1,t.e2,!t.eg⟩) := by\n  rcases t with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> rfl"),
    ("source_relation_not_coarse", "theorem source_relation (x y : EvalTriple) :\n    diagnosticDashboardPrimitiveDifference.ZeroRel x y ↔\n      omegaDiagnosticSetoid.r (toOmega x) (toOmega y) := by\n  change sameDiagnosticDashboardDiff x y = true ↔ EvaluatorGluingDefect.diagClass (toOmega x) = EvaluatorGluingDefect.diagClass (toOmega y)\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide", "theorem source_relation (x y : EvalTriple) :\n    localDashboardPrimitiveDifference.ZeroRel x y ↔\n      omegaDiagnosticSetoid.r (toOmega x) (toOmega y) := by\n  change sameDiagnosticDashboardDiff x y = true ↔ EvaluatorGluingDefect.diagClass (toOmega x) = EvaluatorGluingDefect.diagClass (toOmega y)\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide"),
    ("omega_congruence_not_coarse", "theorem omega_packet_congruent :\n    OmegaCodex.ZeroEquivalence.UnaryCongruent omegaDiagnosticSetoid omegaPacket := by\n  intro x y h\n  have hd := EvaluatorGluingDefect.delta_determined_by_diag_class h\n  have hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y := congrArg Prod.fst h\n  have hg : x.eg = y.eg := congrArg Prod.snd h\n  simp only [omegaPacket, EvaluatorGluingDefect.ngd, EvaluatorGluingDefect.pgd,\n    EvaluatorGluingDefect.zdr, EvaluatorGluingDefect.nz, hd, hl, hg]\n\nabbrev SourceQuotient := OmegaCore.PrimitiveDifference.ResidualQuotient diagnosticDashboardPrimitiveDifference\nabbrev OmegaQuotient := Quotient omegaDiagnosticSetoid", "theorem omega_packet_congruent :\n    OmegaCodex.ZeroEquivalence.UnaryCongruent LggrILocalQuotient.omegaLocalSetoid omegaPacket := by\n  intro x y h\n  have hd := EvaluatorGluingDefect.delta_determined_by_diag_class h\n  have hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y := congrArg Prod.fst h\n  have hg : x.eg = y.eg := congrArg Prod.snd h\n  simp only [omegaPacket, EvaluatorGluingDefect.ngd, EvaluatorGluingDefect.pgd,\n    EvaluatorGluingDefect.zdr, EvaluatorGluingDefect.nz, hd, hl, hg]\n\nabbrev SourceQuotient := OmegaCore.PrimitiveDifference.ResidualQuotient diagnosticDashboardPrimitiveDifference\nabbrev OmegaQuotient := Quotient omegaDiagnosticSetoid"),
    ("factor_not_constant", "theorem factor_correspondence (q : SourceQuotient) : sourceFactor q = omegaFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  exact source_packet x", "theorem factor_correspondence (q : SourceQuotient) : sourceFactor q = omegaPacket (toOmega allGreenTriple) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  exact source_packet x"),
    ("drop_global_from_relation", "def sameDiagnosticDashboardDiff (x y : EvalTriple) : Bool :=\n  (isLocalGreenTriple x == isLocalGreenTriple y) &&\n    (isGlobalGreenTriple x == isGlobalGreenTriple y)", "def sameDiagnosticDashboardDiff (x y : EvalTriple) : Bool :=\n  (isLocalGreenTriple x == isLocalGreenTriple y)"),
    ("packet_delta_sign", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := -tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }"),
    ("packet_ngd_swap", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isPGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }"),
    ("packet_pgd_swap", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isNGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }"),
    ("packet_zdr_invert", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := !isZDRTriple t\n    egd := isEGDTriple t }"),
    ("packet_egd_invert", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := isEGDTriple t }", "def defectPacket (t : EvalTriple) : DefectPacket :=\n  { delta := tripleEvaluatorDefect t\n    ngd := isNGDTriple t\n    pgd := isPGDTriple t\n    zdr := isZDRTriple t\n    egd := !isEGDTriple t }"),
];
#[test]
fn e12_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e12_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e12_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e12_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_diagnostic_quotient_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrIDiagnosticQuotient.lean");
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
    assert!(target.contains("EvaluatorGluingDefect.delta_determined_by_diag_class h"));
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
        &std::fs::read(root.join("dag/derivations/09_information/der_9116/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 21);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
