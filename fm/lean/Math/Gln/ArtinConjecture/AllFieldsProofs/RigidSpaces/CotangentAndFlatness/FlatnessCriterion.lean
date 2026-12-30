import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RRegular5
open TensorProduct

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem flat_step {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] (x : A) (hx : algebraMap A B x ∈ Ring.jacobson B) (reg : IsSMulRegular B x)
    [Module.Flat (A ⧸ Ideal.span {x}) ((A ⧸ Ideal.span {x}) ⊗[A] B)] : Module.Flat A B := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
  set A' := A ⧸ Ideal.span {x} with hA'
  set Ibar : Ideal A' := I.map (Ideal.Quotient.mk (Ideal.span {x})) with hIbar
  let J : Ideal A := Submodule.comap (LinearMap.lsmul A A x) I
  let μ : J →ₗ[A] I := (LinearMap.lsmul A A x).restrict (fun a ha => ha)
  let f : I →ₗ[A] Ibar :=
    { toFun := fun a => ⟨Ideal.Quotient.mk _ (a : A), Ideal.mem_map_of_mem _ a.2⟩
      map_add' := fun a b => Subtype.ext (map_add (Ideal.Quotient.mk (Ideal.span {x})) (a : A) b)
      map_smul' := fun c a => Subtype.ext (by
        simp [Algebra.smul_def]; rfl) }
  have hf : Function.Surjective f := by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hb
    exact ⟨⟨a, ha⟩, rfl⟩
  have hex : Function.Exact μ f := by
    intro a
    constructor
    · intro h
      have h' : Ideal.Quotient.mk (Ideal.span {x}) (a : A) = 0 := congrArg Subtype.val h
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h')
      have e : x * t = (a : A) := by rw [mul_comm]; exact ht
      exact ⟨⟨t, by show x * t ∈ I; rw [e]; exact a.2⟩, Subtype.ext e⟩
    · rintro ⟨t, rfl⟩
      apply Subtype.ext
      show Ideal.Quotient.mk (Ideal.span {x}) (x * (t : A)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x))
  have hbar : Function.Injective ((Ibar.subtype.restrictScalars A).lTensor B) := by
    rw [LinearMap.lTensor_inj_iff_rTensor_inj]
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (R := A') (M := A' ⊗[A] B)
      Ibar.subtype Subtype.val_injective
    let eI := TensorProduct.AlgebraTensorModule.cancelBaseChange A A' A' Ibar B
    let eA := TensorProduct.AlgebraTensorModule.cancelBaseChange A A' A' A' B
    have key : ∀ z, eA (Ibar.subtype.rTensor (A' ⊗[A] B) z) =
        (Ibar.subtype.restrictScalars A).rTensor B (eI z) := by
      intro z
      induction z with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a z =>
        induction z with
        | zero => simp
        | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
        | tmul q b =>
          simp [eI, eA, LinearMap.rTensor_tmul]
    intro u v huv
    obtain ⟨u, rfl⟩ := eI.surjective u
    obtain ⟨v, rfl⟩ := eI.surjective v
    rw [← key, ← key] at huv
    exact congrArg eI (h1 (eA.injective huv))
  let φ (K : Ideal A) := TensorProduct.AlgebraTensorModule.lTensor B B K.subtype
  have hφ : ∀ (K : Ideal A) z, φ K z = K.subtype.lTensor B z := fun K z => rfl
  have regB : IsSMulRegular (B ⊗[A] A) x :=
    ((TensorProduct.rid A B).isSMulRegular_congr x).2 reg
  have step : ∀ z, φ I z = 0 → ∃ w, φ J w = 0 ∧ μ.lTensor B w = z := by
    intro z hz
    rw [hφ] at hz
    have h0 : f.lTensor B z = 0 := by
      apply hbar
      rw [map_zero, ← LinearMap.lTensor_comp_apply]
      have e : (Ibar.subtype.restrictScalars A).comp f =
          (Ideal.Quotient.mkₐ A (Ideal.span {x})).toLinearMap.comp I.subtype := rfl
      rw [e, LinearMap.lTensor_comp_apply, hz, map_zero]
    obtain ⟨w, hw⟩ := (lTensor_exact B hex hf z).1 h0
    refine ⟨w, ?_, hw⟩
    apply regB
    show x • φ J w = x • 0
    rw [smul_zero, hφ]
    have e : I.subtype.comp μ = x • J.subtype := rfl
    rw [← hz, ← hw, ← LinearMap.lTensor_comp_apply, e, LinearMap.lTensor_smul]
    rfl
  have hle : I ≤ J := fun a ha => I.mul_mem_left x ha
  rcases eq_or_lt_of_le hle with heq | hlt
  · let e : J →ₗ[A] I := (LinearEquiv.ofEq J I heq.symm).toLinearMap
    have hk : LinearMap.ker (φ I) ≤ Ideal.span {algebraMap A B x} • LinearMap.ker (φ I) := by
      intro z hz
      obtain ⟨w, hw, hz'⟩ := step z hz
      have hμ : μ = x • e := rfl
      rw [hμ, LinearMap.lTensor_smul, LinearMap.smul_apply, ← algebraMap_smul B x] at hz'
      rw [← hz']
      refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ?_
      show φ I (e.lTensor B w) = 0
      rw [hφ, ← LinearMap.lTensor_comp_apply]
      exact hw
    have hker := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
      (IsNoetherian.noetherian (LinearMap.ker (φ I))) hk
      (by rw [Ideal.span_singleton_le_iff_mem, Ideal.jacobson_bot]; exact hx)
    exact (LinearMap.ker_eq_bot.1 hker : Function.Injective (φ I))
  · refine LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot').2 fun z hz => ?_)
    obtain ⟨w, hw, rfl⟩ := step z hz
    have h0 : w = 0 := ih J hlt (hw.trans (map_zero _).symm)
    rw [h0, map_zero]

theorem flat_of_regular {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] (l : List A) (hm : (Ideal.ofList l).IsMaximal)
    (hj : ∀ a ∈ l, algebraMap A B a ∈ Ring.jacobson B)
    (hr : RingTheory.Sequence.IsWeaklyRegular B l) : Module.Flat A B := by
  induction hn : l.length generalizing A B l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    rw [Ideal.ofList_nil] at hm
    have : Nontrivial A := Submodule.nontrivial_iff A |>.1 ⟨⊥, ⊤, hm.ne_top⟩
    let _ : Field A := (Ring.isField_iff_maximal_bot.2 hm).toField
    infer_instance
  | succ n ih =>
    match l, hn with
    | x :: t, hn =>
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hr
    let π := Ideal.Quotient.mk (Ideal.span {x})
    have hsurj : Function.Surjective
        (Algebra.TensorProduct.includeRight : B →ₐ[A] (A ⧸ Ideal.span {x}) ⊗[A] B) := by
      intro z
      induction z with
      | zero => exact ⟨0, map_zero _⟩
      | add u v hu hv =>
        obtain ⟨u, rfl⟩ := hu
        obtain ⟨v, rfl⟩ := hv
        exact ⟨u + v, map_add _ _ _⟩
      | tmul q b =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        refine ⟨a • b, ?_⟩
        show (1 : A ⧸ Ideal.span {x}) ⊗ₜ[A] (a • b) = Ideal.Quotient.mk _ a ⊗ₜ[A] b
        rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
        rfl
    have : IsNoetherianRing ((A ⧸ Ideal.span {x}) ⊗[A] B) :=
      isNoetherianRing_of_surjective B _ (Algebra.TensorProduct.includeRight : B →ₐ[A] _).toRingHom hsurj
    have hflat : Module.Flat (A ⧸ Ideal.span {x}) ((A ⧸ Ideal.span {x}) ⊗[A] B) := by
      refine ih (t.map π) ?_ ?_ ?_ (by simpa using hn)
      · rw [← Ideal.map_ofList]
        rw [Ideal.ofList_cons] at hm
        have e : (Ideal.ofList t).map π = (Ideal.span {x} ⊔ Ideal.ofList t).map π := by
          rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
        rw [e]
        refine ((Ideal.map_eq_top_or_isMaximal_of_surjective π Ideal.Quotient.mk_surjective hm).resolve_left ?_)
        intro h
        have h2 := congrArg (Ideal.comap π) h
        rw [Ideal.comap_map_quotientMk, Ideal.comap_top, ← sup_assoc, sup_idem] at h2
        exact hm.ne_top h2
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        have h1 := hj a (List.mem_cons_of_mem _ ha)
        have e : algebraMap (A ⧸ Ideal.span {x}) ((A ⧸ Ideal.span {x}) ⊗[A] B) (π a) =
            (Algebra.TensorProduct.includeRight : B →ₐ[A] _) (algebraMap A B a) :=
          (IsScalarTower.algebraMap_apply A (A ⧸ Ideal.span {x}) ((A ⧸ Ideal.span {x}) ⊗[A] B) a).symm.trans
            ((Algebra.TensorProduct.includeRight : B →ₐ[A] _).commutes a).symm
        rw [e, ← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
        intro y
        obtain ⟨y, rfl⟩ := hsurj y
        rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at h1
        have h2 := (h1 y).map (Algebra.TensorProduct.includeRight : B →ₐ[A] (A ⧸ Ideal.span {x}) ⊗[A] B)
        rw [map_add, map_mul, map_one] at h2
        exact h2
      · exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (A ⧸ Ideal.span {x}) _ t).2
          (((QuotSMulTop.equivQuotTensor x B).isWeaklyRegular_congr t).1 hr.2)
    exact flat_step x (hj x List.mem_cons_self) hr.1

end ArtinAllFieldsProofs.RRegular5
