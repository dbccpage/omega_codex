//! E14 exact source, quotient factors, both reconstruction directions and false controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIOneBitReconstruction"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIOneBitReconstruction.lean",
        "LggrE14Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("local_pair_not_negated", "theorem defect_packet_with_local_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectPacketWithLocal x = defectPacketWithLocal y ↔\n      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectPacketWithLocal x = defectPacketWithLocal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide", "theorem defect_packet_with_local_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectPacketWithLocal x = defectPacketWithLocal y ↔\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectPacketWithLocal x = defectPacketWithLocal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide"),
    ("global_pair_not_negated", "theorem defect_packet_with_global_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectPacketWithGlobal x = defectPacketWithGlobal y ↔\n      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectPacketWithGlobal x = defectPacketWithGlobal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide", "theorem defect_packet_with_global_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectPacketWithGlobal x = defectPacketWithGlobal y ↔\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectPacketWithGlobal x = defectPacketWithGlobal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide"),
    ("source_global_equality", "theorem defect_packet_plus_local_determines_global\n    {x y : EvalTriple}\n    (hpacket : defectPacket x = defectPacket y)\n    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x = isGlobalGreenTriple y := by\n  have hpair : defectPacketWithLocal x = defectPacketWithLocal y := by\n    simp [defectPacketWithLocal, hpacket, hlocal]\n  have hdiag :=\n    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2", "theorem defect_packet_plus_local_determines_global\n    {x y : EvalTriple}\n    (hpacket : defectPacket x = defectPacket y)\n    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x ≠ isGlobalGreenTriple y := by\n  have hpair : defectPacketWithLocal x = defectPacketWithLocal y := by\n    simp [defectPacketWithLocal, hpacket, hlocal]\n  have hdiag :=\n    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2"),
    ("source_local_equality", "theorem defect_packet_plus_global_determines_local\n    {x y : EvalTriple}\n    (hpacket : defectPacket x = defectPacket y)\n    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :\n    isLocalGreenTriple x = isLocalGreenTriple y := by\n  have hpair : defectPacketWithGlobal x = defectPacketWithGlobal y := by\n    simp [defectPacketWithGlobal, hpacket, hglobal]\n  have hdiag :=\n    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1", "theorem defect_packet_plus_global_determines_local\n    {x y : EvalTriple}\n    (hpacket : defectPacket x = defectPacket y)\n    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :\n    isLocalGreenTriple x ≠ isLocalGreenTriple y := by\n  have hpair : defectPacketWithGlobal x = defectPacketWithGlobal y := by\n    simp [defectPacketWithGlobal, hpacket, hglobal]\n  have hdiag :=\n    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1"),
    ("defectPacketWithLocal_not_constant_across_classes", "theorem defect_packet_with_local_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,\n      ∀ x : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectPacketWithLocal x := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectPacketWithLocal).2 ?_\n  intro x y hxy\n  exact\n    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy", "theorem defect_packet_with_local_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,\n      ∀ x y : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectPacketWithLocal y := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectPacketWithLocal).2 ?_\n  intro x y hxy\n  exact\n    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy"),
    ("defectPacketWithGlobal_not_constant_across_classes", "theorem defect_packet_with_global_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,\n      ∀ x : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectPacketWithGlobal x := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectPacketWithGlobal).2 ?_\n  intro x y hxy\n  exact\n    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy", "theorem defect_packet_with_global_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,\n      ∀ x y : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectPacketWithGlobal y := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectPacketWithGlobal).2 ?_\n  intro x y hxy\n  exact\n    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy"),
    ("root_needs_local_bit", "theorem E14_defect_packet_plus_local_determines_global {x y : EvalTriple}\n    (hPacket : defectPacket x = defectPacket y)\n    (hLocal : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x = isGlobalGreenTriple y :=\n  defect_packet_plus_local_determines_global hPacket hLocal", "theorem E14_defect_packet_plus_local_determines_global {x y : EvalTriple}\n    (hPacket : defectPacket x = defectPacket y)\n    (hLocal : True) :\n    isGlobalGreenTriple x = isGlobalGreenTriple y :=\n  defect_packet_plus_local_determines_global hPacket hLocal"),
    ("root_global_equality", "theorem E14_defect_packet_plus_local_determines_global {x y : EvalTriple}\n    (hPacket : defectPacket x = defectPacket y)\n    (hLocal : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x = isGlobalGreenTriple y :=\n  defect_packet_plus_local_determines_global hPacket hLocal", "theorem E14_defect_packet_plus_local_determines_global {x y : EvalTriple}\n    (hPacket : defectPacket x = defectPacket y)\n    (hLocal : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x ≠ isGlobalGreenTriple y :=\n  defect_packet_plus_local_determines_global hPacket hLocal"),
    ("omega_needs_local_bit", "theorem omega_packet_plus_local_determines_global {x y : EvaluatorGluingDefect.EvalTriple}\n    (hp : omegaPacket x = omegaPacket y) (hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y) :\n    x.eg = y.eg :=\n  EvaluatorGluingDefect.delta_plus_local_determines_global (congrArg DefectPacket.delta hp) hl", "theorem omega_packet_plus_local_determines_global {x y : EvaluatorGluingDefect.EvalTriple}\n    (hp : omegaPacket x = omegaPacket y) (hl : True) :\n    x.eg = y.eg :=\n  EvaluatorGluingDefect.delta_plus_local_determines_global (congrArg DefectPacket.delta hp) hl"),
    ("omega_needs_global_bit", "theorem omega_packet_plus_global_determines_local {x y : EvaluatorGluingDefect.EvalTriple}\n    (hp : omegaPacket x = omegaPacket y) (hg : x.eg = y.eg) :\n    EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y :=\n  EvaluatorGluingDefect.delta_plus_global_determines_local (congrArg DefectPacket.delta hp) hg", "theorem omega_packet_plus_global_determines_local {x y : EvaluatorGluingDefect.EvalTriple}\n    (hp : omegaPacket x = omegaPacket y) (hg : True) :\n    EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y :=\n  EvaluatorGluingDefect.delta_plus_global_determines_local (congrArg DefectPacket.delta hp) hg"),
    ("local_packet_alone_not_diagnostic", "theorem omega_local_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    omegaPacketWithLocal x = omegaPacketWithLocal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    have hp : omegaPacket x = omegaPacket y := congrArg Prod.fst h\n    have hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y := congrArg Prod.snd h\n    have hk := (EvaluatorGluingDefect.kind_eq_iff_delta_eq x y).mpr (congrArg DefectPacket.delta hp)\n    exact (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mp ⟨hk,hl⟩\n  · intro h\n    exact Prod.ext (omega_packet_congruent x y h) (congrArg Prod.fst h)", "theorem omega_local_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    (omegaPacketWithLocal x).1 = (omegaPacketWithLocal y).1 ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    have hp : omegaPacket x = omegaPacket y := congrArg Prod.fst h\n    have hl : EvaluatorGluingDefect.loc x = EvaluatorGluingDefect.loc y := congrArg Prod.snd h\n    have hk := (EvaluatorGluingDefect.kind_eq_iff_delta_eq x y).mpr (congrArg DefectPacket.delta hp)\n    exact (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mp ⟨hk,hl⟩\n  · intro h\n    exact Prod.ext (omega_packet_congruent x y h) (congrArg Prod.fst h)"),
    ("global_packet_alone_not_diagnostic", "theorem omega_global_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    omegaPacketWithGlobal x = omegaPacketWithGlobal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    have hp : omegaPacket x = omegaPacket y := congrArg Prod.fst h\n    have hg : x.eg = y.eg := congrArg Prod.snd h\n    have hk := (EvaluatorGluingDefect.kind_eq_iff_delta_eq x y).mpr (congrArg DefectPacket.delta hp)\n    exact (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mp ⟨hk,hg⟩\n  · intro h\n    exact Prod.ext (omega_packet_congruent x y h) (congrArg (fun p : Bool × Bool => p.2) h)", "theorem omega_global_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    (omegaPacketWithGlobal x).1 = (omegaPacketWithGlobal y).1 ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    have hp : omegaPacket x = omegaPacket y := congrArg Prod.fst h\n    have hg : x.eg = y.eg := congrArg Prod.snd h\n    have hk := (EvaluatorGluingDefect.kind_eq_iff_delta_eq x y).mpr (congrArg DefectPacket.delta hp)\n    exact (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mp ⟨hk,hg⟩\n  · intro h\n    exact Prod.ext (omega_packet_congruent x y h) (congrArg (fun p : Bool × Bool => p.2) h)"),
    ("local_factor_cannot_be_global", "theorem local_factor_correspondence (q : SourceQuotient) :\n    sourceLocalFactor q = omegaLocalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_local_pair", "theorem local_factor_correspondence (q : SourceQuotient) :\n    sourceLocalFactor q = omegaGlobalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_local_pair"),
    ("global_factor_cannot_be_local", "theorem global_factor_correspondence (q : SourceQuotient) :\n    sourceGlobalFactor q = omegaGlobalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_global_pair", "theorem global_factor_correspondence (q : SourceQuotient) :\n    sourceGlobalFactor q = omegaLocalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_global_pair"),
    ("local_unique_not_unequal", "theorem source_local_factor_unique (F : SourceQuotient → DefectPacket × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithLocal x) : F = sourceLocalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectPacketWithLocal\n    (fun x y h => (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF", "theorem source_local_factor_unique (F : SourceQuotient → DefectPacket × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithLocal x) : F ≠ sourceLocalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectPacketWithLocal\n    (fun x y h => (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF"),
    ("global_unique_not_unequal", "theorem source_global_factor_unique (F : SourceQuotient → DefectPacket × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithGlobal x) : F = sourceGlobalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectPacketWithGlobal\n    (fun x y h => (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF", "theorem source_global_factor_unique (F : SourceQuotient → DefectPacket × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectPacketWithGlobal x) : F ≠ sourceGlobalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectPacketWithGlobal\n    (fun x y h => (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF"),
    ("source_local_bit_transport", "theorem source_local_pair (x : EvalTriple) :\n    defectPacketWithLocal x = omegaPacketWithLocal (toOmega x) :=\n  Prod.ext (source_packet x) (LggrIPacketInsufficiency.source_verdicts x).1", "theorem source_local_pair (x : EvalTriple) :\n    defectPacketWithLocal x = omegaPacketWithGlobal (toOmega x) :=\n  Prod.ext (source_packet x) (LggrIPacketInsufficiency.source_verdicts x).1"),
    ("source_global_bit_transport", "theorem source_global_pair (x : EvalTriple) :\n    defectPacketWithGlobal x = omegaPacketWithGlobal (toOmega x) :=\n  Prod.ext (source_packet x) (LggrIPacketInsufficiency.source_verdicts x).2", "theorem source_global_pair (x : EvalTriple) :\n    defectPacketWithGlobal x = omegaPacketWithLocal (toOmega x) :=\n  Prod.ext (source_packet x) (LggrIPacketInsufficiency.source_verdicts x).2"),
    ("defectPacketWithLocal_wrong_bit", "def defectPacketWithLocal (t : EvalTriple) : DefectPacket × Bool :=\n  (defectPacket t, isLocalGreenTriple t)", "def defectPacketWithLocal (t : EvalTriple) : DefectPacket × Bool :=\n  (defectPacket t, isGlobalGreenTriple t)"),
    ("defectPacketWithGlobal_wrong_bit", "def defectPacketWithGlobal (t : EvalTriple) : DefectPacket × Bool :=\n  (defectPacket t, isGlobalGreenTriple t)", "def defectPacketWithGlobal (t : EvalTriple) : DefectPacket × Bool :=\n  (defectPacket t, isLocalGreenTriple t)"),
];
#[test]
fn e14_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e14_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e14_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e14_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_one_bit_reconstruction_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrIOneBitReconstruction.lean");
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
        "EvaluatorGluingDefect.delta_plus_local_determines_global",
        "EvaluatorGluingDefect.delta_plus_global_determines_local",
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
        &std::fs::read(root.join("dag/derivations/09_information/der_9118/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 23);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
