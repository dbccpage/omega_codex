//! E17 exact source and quotient transport; empty-carrier and false-claim controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.LggrICarrierKernel"),
    ..Harness::new(
        "lean4/WitnessedDifference/LggrICarrierKernel.lean",
        "LggrE17Mutant.lean",
    )
};
const MUTATIONS: &[Mutation] = &[
    ("source_relation_not_negated", "theorem carrierKernelPD_zeroRel {Ω : Type u} {P : Type v} (π : Ω → P) (a b : Ω) :\n    (carrierKernelPD π).ZeroRel a b ↔ π a = π b :=\n  Iff.rfl\n\n/-- The evaluator induced by a bounded observer carrier: `E_{C_K} = e_K ∘ π_K`. -/", "theorem carrierKernelPD_zeroRel {Ω : Type u} {P : Type v} (π : Ω → P) (a b : Ω) :\n    (carrierKernelPD π).ZeroRel a b ↔ π a ≠ π b :=\n  Iff.rfl\n\n/-- The evaluator induced by a bounded observer carrier: `E_{C_K} = e_K ∘ π_K`. -/"),
    ("induced_verdict_constancy", "theorem kernel_constancy {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)\n    {γ γ' : Ω} (h : π γ = π γ') :\n    inducedEvaluator π e γ = inducedEvaluator π e γ' := by\n  unfold inducedEvaluator\n  rw [h]", "theorem kernel_constancy {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)\n    {γ γ' : Ω} (h : π γ = π γ') :\n    inducedEvaluator π e γ ≠ inducedEvaluator π e γ' := by\n  unfold inducedEvaluator\n  rw [h]"),
    ("E17_carrier_collision_induces_zero_relation_not_negated", "theorem E17_carrier_collision_induces_zero_relation {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :\n    (carrierKernelPD π).ZeroRel x y :=\n  (carrierKernelPD_zeroRel π x y).mpr hFiber", "theorem E17_carrier_collision_induces_zero_relation {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :\n    ¬ (carrierKernelPD π).ZeroRel x y :=\n  (carrierKernelPD_zeroRel π x y).mpr hFiber"),
    ("E17_carrier_cannot_separate_witness_not_negated", "theorem E17_carrier_cannot_separate_witness {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :\n    (carrierKernelPD π).ZeroRel x y :=\n  E17_carrier_collision_induces_zero_relation π x y hFiber", "theorem E17_carrier_cannot_separate_witness {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :\n    ¬ (carrierKernelPD π).ZeroRel x y :=\n  E17_carrier_collision_induces_zero_relation π x y hFiber"),
    ("omega_relation_not_negated", "theorem omega_relation {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :\n    OmegaCodex.ZeroEquivalence.ZeroRel (omegaCarrierKernel π) x y ↔ π x = π y := Iff.rfl", "theorem omega_relation {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :\n    OmegaCodex.ZeroEquivalence.ZeroRel (omegaCarrierKernel π) x y ↔ π x ≠ π y := Iff.rfl"),
    ("relations_agree", "theorem relation_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :\n    (carrierKernelPD π).ZeroRel x y ↔ OmegaCodex.ZeroEquivalence.ZeroRel (omegaCarrierKernel π) x y := Iff.rfl", "theorem relation_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :\n    (carrierKernelPD π).ZeroRel x y ↔ ¬ OmegaCodex.ZeroEquivalence.ZeroRel (omegaCarrierKernel π) x y := Iff.rfl"),
    ("forward_computes", "theorem to_omega_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    toOmegaQuotient π (sourceClass π x) = omegaClass π x := rfl", "theorem to_omega_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    toOmegaQuotient π (sourceClass π x) ≠ omegaClass π x := rfl"),
    ("backward_computes", "theorem from_omega_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    fromOmegaQuotient π (omegaClass π x) = sourceClass π x := rfl", "theorem from_omega_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    fromOmegaQuotient π (omegaClass π x) ≠ sourceClass π x := rfl"),
    ("quotient_left_inverse", "theorem quotient_left_inverse {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    fromOmegaQuotient π (toOmegaQuotient π q) = q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl", "theorem quotient_left_inverse {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    fromOmegaQuotient π (toOmegaQuotient π q) ≠ q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl"),
    ("quotient_right_inverse", "theorem quotient_right_inverse {Ω : Type u} {P : Type v} (π : Ω → P) (q : OmegaQuotient π) :\n    toOmegaQuotient π (fromOmegaQuotient π q) = q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl", "theorem quotient_right_inverse {Ω : Type u} {P : Type v} (π : Ω → P) (q : OmegaQuotient π) :\n    toOmegaQuotient π (fromOmegaQuotient π q) ≠ q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl"),
    ("class_equality_exact", "theorem source_class_eq_iff_carrier {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :\n    sourceClass π x = sourceClass π y ↔ π x = π y := by\n  have h := OmegaCodex.ZeroEquivalence.classOf_eq_iff_zeroRel (omegaCarrierKernel π) x y\n  constructor\n  · intro eq\n    exact h.mp (congrArg (toOmegaQuotient π) eq)\n  · intro eq\n    exact congrArg (fromOmegaQuotient π) (h.mpr eq)", "theorem source_class_eq_iff_carrier {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :\n    sourceClass π x = sourceClass π y ↔ π x ≠ π y := by\n  have h := OmegaCodex.ZeroEquivalence.classOf_eq_iff_zeroRel (omegaCarrierKernel π) x y\n  constructor\n  · intro eq\n    exact h.mp (congrArg (toOmegaQuotient π) eq)\n  · intro eq\n    exact congrArg (fromOmegaQuotient π) (h.mpr eq)"),
    ("collision_identifies_classes", "theorem collision_classes {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) (h : π x = π y) :\n    sourceClass π x = sourceClass π y :=\n  (source_class_eq_iff_carrier π x y).mpr h", "theorem collision_classes {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) (h : π x = π y) :\n    sourceClass π x ≠ sourceClass π y :=\n  (source_class_eq_iff_carrier π x y).mpr h"),
    ("separation_distinguishes_classes", "theorem separation_classes {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) (h : π x ≠ π y) :\n    sourceClass π x ≠ sourceClass π y :=\n  fun eq => h ((source_class_eq_iff_carrier π x y).mp eq)", "theorem separation_classes {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) (h : π x ≠ π y) :\n    sourceClass π x = sourceClass π y :=\n  fun eq => h ((source_class_eq_iff_carrier π x y).mp eq)"),
    ("source_key_mk", "theorem source_key_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    sourceKey π (sourceClass π x) = π x := rfl", "theorem source_key_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    sourceKey π (sourceClass π x) ≠ π x := rfl"),
    ("omega_key_mk", "theorem omega_key_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    omegaKey π (omegaClass π x) = π x := rfl", "theorem omega_key_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :\n    omegaKey π (omegaClass π x) ≠ π x := rfl"),
    ("keys_correspond", "theorem key_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    sourceKey π q = omegaKey π (toOmegaQuotient π q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl", "theorem key_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    sourceKey π q ≠ omegaKey π (toOmegaQuotient π q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl"),
    ("key_injectivity", "theorem source_key_injective {Ω : Type u} {P : Type v} (π : Ω → P) (q r : SourceQuotient π) :\n    sourceKey π q = sourceKey π r ↔ q = r := by\n  refine Quotient.inductionOn₂ q r ?_\n  intro x y\n  exact (source_class_eq_iff_carrier π x y).symm", "theorem source_key_injective {Ω : Type u} {P : Type v} (π : Ω → P) (q r : SourceQuotient π) :\n    sourceKey π q = sourceKey π r ↔ q ≠ r := by\n  refine Quotient.inductionOn₂ q r ?_\n  intro x y\n  exact (source_class_eq_iff_carrier π x y).symm"),
    ("key_is_realized", "theorem source_key_realized {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    ∃ x : Ω, π x = sourceKey π q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  exact ⟨x,rfl⟩", "theorem source_key_realized {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    ∃ x : Ω, π x ≠ sourceKey π q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  exact ⟨x,rfl⟩"),
    ("source_readout_mk", "theorem source_readout_mk {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (x : Ω) :\n    sourceReadout π e (sourceClass π x) = inducedEvaluator π e x := rfl", "theorem source_readout_mk {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (x : Ω) :\n    sourceReadout π e (sourceClass π x) ≠ inducedEvaluator π e x := rfl"),
    ("omega_readout_mk", "theorem omega_readout_mk {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (x : Ω) :\n    omegaReadout π e (omegaClass π x) = inducedEvaluator π e x := rfl", "theorem omega_readout_mk {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (x : Ω) :\n    omegaReadout π e (omegaClass π x) ≠ inducedEvaluator π e x := rfl"),
    ("readouts_correspond", "theorem readout_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (q : SourceQuotient π) :\n    sourceReadout π e q = omegaReadout π e (toOmegaQuotient π q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl", "theorem readout_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (q : SourceQuotient π) :\n    sourceReadout π e q ≠ omegaReadout π e (toOmegaQuotient π q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl"),
    ("readout_unique", "theorem source_readout_unique {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)\n    (F : SourceQuotient π → Bool) (hF : ∀ x, F (sourceClass π x) = inducedEvaluator π e x) :\n    F = sourceReadout π e :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid (carrierKernelPD π))\n    (inducedEvaluator π e) (fun _ _ h => kernel_constancy π e h) F hF", "theorem source_readout_unique {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)\n    (F : SourceQuotient π → Bool) (hF : ∀ x, F (sourceClass π x) = inducedEvaluator π e x) :\n    F ≠ sourceReadout π e :=\n  OmegaCodex.ZeroEquivalence.unaryFactor_unique\n    (OmegaCore.PrimitiveDifference.zeroSetoid (carrierKernelPD π))\n    (inducedEvaluator π e) (fun _ _ h => kernel_constancy π e h) F hF"),
    ("readout_via_key", "theorem source_readout_from_key {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (q : SourceQuotient π) :\n    sourceReadout π e q = e (sourceKey π q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl", "theorem source_readout_from_key {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (q : SourceQuotient π) :\n    sourceReadout π e q ≠ e (sourceKey π q) := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  rfl"),
    ("empty_source_quotient", "theorem empty_source_quotient {P : Type v} (π : Empty → P) :\n    ¬ Nonempty (SourceQuotient π) := by\n  rintro ⟨q⟩\n  refine Quotient.inductionOn q ?_\n  intro x\n  cases x", "theorem empty_source_quotient {P : Type v} (π : Empty → P) :\n    Nonempty (SourceQuotient π) := by\n  rintro ⟨q⟩\n  refine Quotient.inductionOn q ?_\n  intro x\n  cases x"),
    ("empty_omega_quotient", "theorem empty_omega_quotient {P : Type v} (π : Empty → P) :\n    ¬ Nonempty (OmegaQuotient π) :=\n  fun ⟨q⟩ => empty_source_quotient π ⟨fromOmegaQuotient π q⟩", "theorem empty_omega_quotient {P : Type v} (π : Empty → P) :\n    Nonempty (OmegaQuotient π) :=\n  fun ⟨q⟩ => empty_source_quotient π ⟨fromOmegaQuotient π q⟩"),
    ("subsingleton_exact", "theorem source_quotient_subsingleton_iff {Ω : Type u} {P : Type v} (π : Ω → P) :\n    Subsingleton (SourceQuotient π) ↔ ∀ x y, π x = π y := by\n  constructor\n  · intro h x y\n    exact (source_class_eq_iff_carrier π x y).mp (h.elim _ _)\n  · intro h\n    have ht := (OmegaCodex.ZeroEquivalence.quotient_subsingleton_iff (omegaCarrierKernel π)).mpr h\n    constructor\n    intro q r\n    have eq := congrArg (fromOmegaQuotient π) (ht.elim (toOmegaQuotient π q) (toOmegaQuotient π r))\n    simpa only [quotient_left_inverse] using eq", "theorem source_quotient_subsingleton_iff {Ω : Type u} {P : Type v} (π : Ω → P) :\n    Subsingleton (SourceQuotient π) ↔ ∀ x y, π x ≠ π y := by\n  constructor\n  · intro h x y\n    exact (source_class_eq_iff_carrier π x y).mp (h.elim _ _)\n  · intro h\n    have ht := (OmegaCodex.ZeroEquivalence.quotient_subsingleton_iff (omegaCarrierKernel π)).mpr h\n    constructor\n    intro q r\n    have eq := congrArg (fromOmegaQuotient π) (ht.elim (toOmegaQuotient π q) (toOmegaQuotient π r))\n    simpa only [quotient_left_inverse] using eq"),
    ("root_needs_collision", "theorem E17_carrier_collision_induces_zero_relation {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :\n    (carrierKernelPD π).ZeroRel x y :=\n  (carrierKernelPD_zeroRel π x y).mpr hFiber", "theorem E17_carrier_collision_induces_zero_relation {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x ≠ π y) :\n    (carrierKernelPD π).ZeroRel x y :=\n  (carrierKernelPD_zeroRel π x y).mpr hFiber"),
    ("realized_image_not_entire_codomain", "theorem source_key_realized {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    ∃ x : Ω, π x = sourceKey π q := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  exact ⟨x,rfl⟩", "theorem source_key_realized {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :\n    ∀ p : P, ∃ x : Ω, π x = p := by\n  refine Quotient.inductionOn q ?_\n  intro x\n  exact ⟨x,rfl⟩"),
];
#[test]
fn e17_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn e17_original_compiles() {
    H.assert_original_compiles()
}
#[test]
fn e17_false_variants_fail() {
    H.assert_mutations_fail(MUTATIONS)
}
#[test]
fn e17_exact_source_and_fixture_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_carrier_kernel_source_custody.json"),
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
    let target = norm("lean4/WitnessedDifference/LggrICarrierKernel.lean");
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
        "OmegaCodex.ZeroEquivalence.classOf_eq_iff_zeroRel",
        "OmegaCodex.ZeroEquivalence.quotient_subsingleton_iff",
        "OmegaCodex.ZeroEquivalence.unaryFactor_unique",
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
    let full = audit["source_slice_text_lf"].as_str().unwrap();
    assert_eq!(
        sha256_hex(full.as_bytes()),
        audit["source_slice_sha256_lf"].as_str().unwrap()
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
        &std::fs::read(root.join("dag/derivations/09_information/der_9121/evidence/lean.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(receipt["theorems_checked"], 26);
    for deps in receipt["dependencies"].as_object().unwrap().values() {
        assert!(deps
            .as_array()
            .unwrap()
            .iter()
            .all(|d| d == "propext" || d == "Quot.sound"));
    }
    assert_eq!(m["lggr_deletion_eligible"], false);
}
