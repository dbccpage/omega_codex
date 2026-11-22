//! E15 exact source, enum/quotient transport, reconstruction and false controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrIDefectKindNormalForm"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrIDefectKindNormalForm.lean",
        "LggrE15Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("packet_kind_not_negated", "theorem defect_packet_eq_iff_defect_kind_eq\n    (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔ defectKind x = defectKind y := by\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide", "theorem defect_packet_eq_iff_defect_kind_eq\n    (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔ defectKind x ≠ defectKind y := by\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide"),
    ("local_pair_not_negated", "theorem defect_kind_with_local_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectKindWithLocal x = defectKindWithLocal y ↔\n      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectKindWithLocal x = defectKindWithLocal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide", "theorem defect_kind_with_local_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectKindWithLocal x = defectKindWithLocal y ↔\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectKindWithLocal x = defectKindWithLocal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide"),
    ("local_reconstruction_equality", "theorem defect_kind_plus_local_determines_global\n    {x y : EvalTriple}\n    (hkind : defectKind x = defectKind y)\n    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x = isGlobalGreenTriple y := by\n  have hpair : defectKindWithLocal x = defectKindWithLocal y := by\n    simp [defectKindWithLocal, hkind, hlocal]\n  have hdiag :=\n    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2", "theorem defect_kind_plus_local_determines_global\n    {x y : EvalTriple}\n    (hkind : defectKind x = defectKind y)\n    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x ≠ isGlobalGreenTriple y := by\n  have hpair : defectKindWithLocal x = defectKindWithLocal y := by\n    simp [defectKindWithLocal, hkind, hlocal]\n  have hdiag :=\n    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2"),
    ("local_factor_not_constant", "theorem defect_kind_with_local_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,\n      ∀ x : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectKindWithLocal x := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectKindWithLocal).2 ?_\n  intro x y hxy\n  exact\n    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy", "theorem defect_kind_with_local_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,\n      ∀ x y : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectKindWithLocal y := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectKindWithLocal).2 ?_\n  intro x y hxy\n  exact\n    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy"),
    ("global_pair_not_negated", "theorem defect_kind_with_global_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectKindWithGlobal x = defectKindWithGlobal y ↔\n      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectKindWithGlobal x = defectKindWithGlobal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide", "theorem defect_kind_with_global_eq_iff_diagnostic_dashboard_zero\n    (x y : EvalTriple) :\n    defectKindWithGlobal x = defectKindWithGlobal y ↔\n      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by\n  change defectKindWithGlobal x = defectKindWithGlobal y ↔ sameDiagnosticDashboardDiff x y = true\n  rcases x with ⟨a,b,c⟩\n  rcases y with ⟨d,e,f⟩\n  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide"),
    ("global_reconstruction_equality", "theorem defect_kind_plus_global_determines_local\n    {x y : EvalTriple}\n    (hkind : defectKind x = defectKind y)\n    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :\n    isLocalGreenTriple x = isLocalGreenTriple y := by\n  have hpair : defectKindWithGlobal x = defectKindWithGlobal y := by\n    simp [defectKindWithGlobal, hkind, hglobal]\n  have hdiag :=\n    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1", "theorem defect_kind_plus_global_determines_local\n    {x y : EvalTriple}\n    (hkind : defectKind x = defectKind y)\n    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :\n    isLocalGreenTriple x ≠ isLocalGreenTriple y := by\n  have hpair : defectKindWithGlobal x = defectKindWithGlobal y := by\n    simp [defectKindWithGlobal, hkind, hglobal]\n  have hdiag :=\n    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair\n  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1"),
    ("global_factor_not_constant", "theorem defect_kind_with_global_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,\n      ∀ x : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectKindWithGlobal x := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectKindWithGlobal).2 ?_\n  intro x y hxy\n  exact\n    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy", "theorem defect_kind_with_global_factors_through_diagnostic_dashboard :\n    ∃ F :\n        OmegaCore.PrimitiveDifference.ResidualQuotient\n            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,\n      ∀ x y : EvalTriple,\n        F (OmegaCore.PrimitiveDifference.classOf\n              diagnosticDashboardPrimitiveDifference x) =\n          defectKindWithGlobal y := by\n  refine\n    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent\n      diagnosticDashboardPrimitiveDifference defectKindWithGlobal).2 ?_\n  intro x y hxy\n  exact\n    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy"),
    ("root_equivalence_not_negated", "theorem E15_defect_packet_eq_iff_defect_kind_eq (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔ defectKind x = defectKind y :=\n  defect_packet_eq_iff_defect_kind_eq x y", "theorem E15_defect_packet_eq_iff_defect_kind_eq (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔ defectKind x ≠ defectKind y :=\n  defect_packet_eq_iff_defect_kind_eq x y"),
    ("omega_packet_equivalence_not_negated", "theorem packet_equivalence_via_omega (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔ defectKind x = defectKind y := by\n  constructor\n  · intro h\n    have hk := (LggrIPacketInsufficiency.source_packet_eq_iff_omega_kind x y).mp h\n    rw [← kind_correspondence,← kind_correspondence] at hk\n    have hh := congrArg fromOmegaKind hk\n    simpa only [kind_left_inverse] using hh\n  · intro h\n    apply (LggrIPacketInsufficiency.source_packet_eq_iff_omega_kind x y).mpr\n    rw [← kind_correspondence,← kind_correspondence,h]", "theorem packet_equivalence_via_omega (x y : EvalTriple) :\n    defectPacket x = defectPacket y ↔ defectKind x ≠ defectKind y := by\n  constructor\n  · intro h\n    have hk := (LggrIPacketInsufficiency.source_packet_eq_iff_omega_kind x y).mp h\n    rw [← kind_correspondence,← kind_correspondence] at hk\n    have hh := congrArg fromOmegaKind hk\n    simpa only [kind_left_inverse] using hh\n  · intro h\n    apply (LggrIPacketInsufficiency.source_packet_eq_iff_omega_kind x y).mpr\n    rw [← kind_correspondence,← kind_correspondence,h]"),
    ("local_omega_reconstruction_needs_bit", "theorem source_local_reconstruction_via_omega {x y : EvalTriple}\n    (hk : defectKind x = defectKind y) (hl : isLocalGreenTriple x = isLocalGreenTriple y) :\n    isGlobalGreenTriple x = isGlobalGreenTriple y := by\n  have ko : EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by\n    rw [← kind_correspondence,← kind_correspondence,hk]\n  have lo := (LggrIPacketInsufficiency.source_verdicts x).1.symm.trans\n    (hl.trans (LggrIPacketInsufficiency.source_verdicts y).1)\n  have go := EvaluatorGluingDefect.delta_plus_local_determines_global\n    ((EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).mp ko) lo\n  exact (LggrIPacketInsufficiency.source_verdicts x).2.trans\n    (go.trans (LggrIPacketInsufficiency.source_verdicts y).2.symm)", "theorem source_local_reconstruction_via_omega {x y : EvalTriple}\n    (hk : defectKind x = defectKind y) (hl : True) :\n    isGlobalGreenTriple x = isGlobalGreenTriple y := by\n  have ko : EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by\n    rw [← kind_correspondence,← kind_correspondence,hk]\n  have lo := (LggrIPacketInsufficiency.source_verdicts x).1.symm.trans\n    (hl.trans (LggrIPacketInsufficiency.source_verdicts y).1)\n  have go := EvaluatorGluingDefect.delta_plus_local_determines_global\n    ((EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).mp ko) lo\n  exact (LggrIPacketInsufficiency.source_verdicts x).2.trans\n    (go.trans (LggrIPacketInsufficiency.source_verdicts y).2.symm)"),
    ("local_kind_alone_not_diagnostic", "theorem omega_local_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    omegaKindWithLocal x = omegaKindWithLocal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    exact (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mp\n      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩\n  · intro h\n    have hh := (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mpr h\n    exact Prod.ext hh.1 hh.2", "theorem omega_local_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    (omegaKindWithLocal x).1 = (omegaKindWithLocal y).1 ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    exact (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mp\n      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩\n  · intro h\n    have hh := (EvaluatorGluingDefect.packet_with_local_iff_diag_class x y).mpr h\n    exact Prod.ext hh.1 hh.2"),
    ("local_factor_cannot_swap_bit", "theorem local_factor_correspondence (q : SourceQuotient) :\n    toOmegaPair (sourceLocalFactor q) = omegaLocalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_local_pair", "theorem local_factor_correspondence (q : SourceQuotient) :\n    toOmegaPair (sourceLocalFactor q) = omegaGlobalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_local_pair"),
    ("local_factor_unique_not_unequal", "theorem source_local_factor_unique (F : SourceQuotient → DefectKind × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithLocal x) : F = sourceLocalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectKindWithLocal\n    (fun x y h => (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF", "theorem source_local_factor_unique (F : SourceQuotient → DefectKind × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithLocal x) : F ≠ sourceLocalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectKindWithLocal\n    (fun x y h => (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF"),
    ("local_pair_cannot_swap_bit", "theorem source_local_pair (x : EvalTriple) :\n    toOmegaPair (defectKindWithLocal x) = omegaKindWithLocal (toOmega x) :=\n  Prod.ext (kind_correspondence x) (LggrIPacketInsufficiency.source_verdicts x).1", "theorem source_local_pair (x : EvalTriple) :\n    toOmegaPair (defectKindWithLocal x) = omegaKindWithGlobal (toOmega x) :=\n  Prod.ext (kind_correspondence x) (LggrIPacketInsufficiency.source_verdicts x).1"),
    ("global_omega_reconstruction_needs_bit", "theorem source_global_reconstruction_via_omega {x y : EvalTriple}\n    (hk : defectKind x = defectKind y) (hg : isGlobalGreenTriple x = isGlobalGreenTriple y) :\n    isLocalGreenTriple x = isLocalGreenTriple y := by\n  have ko : EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by\n    rw [← kind_correspondence,← kind_correspondence,hk]\n  have go := (LggrIPacketInsufficiency.source_verdicts x).2.symm.trans\n    (hg.trans (LggrIPacketInsufficiency.source_verdicts y).2)\n  have lo := EvaluatorGluingDefect.delta_plus_global_determines_local\n    ((EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).mp ko) go\n  exact (LggrIPacketInsufficiency.source_verdicts x).1.trans\n    (lo.trans (LggrIPacketInsufficiency.source_verdicts y).1.symm)", "theorem source_global_reconstruction_via_omega {x y : EvalTriple}\n    (hk : defectKind x = defectKind y) (hg : True) :\n    isLocalGreenTriple x = isLocalGreenTriple y := by\n  have ko : EvaluatorGluingDefect.kindOf (toOmega x) = EvaluatorGluingDefect.kindOf (toOmega y) := by\n    rw [← kind_correspondence,← kind_correspondence,hk]\n  have go := (LggrIPacketInsufficiency.source_verdicts x).2.symm.trans\n    (hg.trans (LggrIPacketInsufficiency.source_verdicts y).2)\n  have lo := EvaluatorGluingDefect.delta_plus_global_determines_local\n    ((EvaluatorGluingDefect.kind_eq_iff_delta_eq _ _).mp ko) go\n  exact (LggrIPacketInsufficiency.source_verdicts x).1.trans\n    (lo.trans (LggrIPacketInsufficiency.source_verdicts y).1.symm)"),
    ("global_kind_alone_not_diagnostic", "theorem omega_global_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    omegaKindWithGlobal x = omegaKindWithGlobal y ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    exact (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mp\n      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩\n  · intro h\n    have hh := (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mpr h\n    exact Prod.ext hh.1 hh.2", "theorem omega_global_pair_iff_diagnostic (x y : EvaluatorGluingDefect.EvalTriple) :\n    (omegaKindWithGlobal x).1 = (omegaKindWithGlobal y).1 ↔ EvaluatorGluingDefect.diagClass x = EvaluatorGluingDefect.diagClass y := by\n  constructor\n  · intro h\n    exact (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mp\n      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩\n  · intro h\n    have hh := (EvaluatorGluingDefect.packet_with_global_iff_diag_class x y).mpr h\n    exact Prod.ext hh.1 hh.2"),
    ("global_factor_cannot_swap_bit", "theorem global_factor_correspondence (q : SourceQuotient) :\n    toOmegaPair (sourceGlobalFactor q) = omegaGlobalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_global_pair", "theorem global_factor_correspondence (q : SourceQuotient) :\n    toOmegaPair (sourceGlobalFactor q) = omegaLocalFactor (toOmegaQuotient q) := by\n  refine Quotient.inductionOn q ?_\n  exact source_global_pair"),
    ("global_factor_unique_not_unequal", "theorem source_global_factor_unique (F : SourceQuotient → DefectKind × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithGlobal x) : F = sourceGlobalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectKindWithGlobal\n    (fun x y h => (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF", "theorem source_global_factor_unique (F : SourceQuotient → DefectKind × Bool)\n    (hF : ∀ x, F (OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference x) = defectKindWithGlobal x) : F ≠ sourceGlobalFactor :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid diagnosticDashboardPrimitiveDifference) defectKindWithGlobal\n    (fun x y h => (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).mpr h) F hF"),
    ("global_pair_cannot_swap_bit", "theorem source_global_pair (x : EvalTriple) :\n    toOmegaPair (defectKindWithGlobal x) = omegaKindWithGlobal (toOmega x) :=\n  Prod.ext (kind_correspondence x) (LggrIPacketInsufficiency.source_verdicts x).2", "theorem source_global_pair (x : EvalTriple) :\n    toOmegaPair (defectKindWithGlobal x) = omegaKindWithLocal (toOmega x) :=\n  Prod.ext (kind_correspondence x) (LggrIPacketInsufficiency.source_verdicts x).2"),
    ("forward_ngd", "| .ngd => .negative", "| .ngd => .positive"),
    ("inverse_positive", "| .positive => .pgd", "| .positive => .ngd"),
    ("kind_transport_not_negated", "theorem kind_correspondence (x : EvalTriple) :\n    toOmegaKind (defectKind x) = EvaluatorGluingDefect.kindOf (toOmega x) := by\n  rcases x with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> rfl", "theorem kind_correspondence (x : EvalTriple) :\n    toOmegaKind (defectKind x) ≠ EvaluatorGluingDefect.kindOf (toOmega x) := by\n  rcases x with ⟨a,b,c⟩\n  cases a <;> cases b <;> cases c <;> rfl"),
];
#[test]
fn e15_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e15_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e15_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e15_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_defect_kind_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrIDefectKindNormalForm.lean");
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
        &std::fs::read(root.join("dag/derivations/09_information/der_9119/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 29);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
