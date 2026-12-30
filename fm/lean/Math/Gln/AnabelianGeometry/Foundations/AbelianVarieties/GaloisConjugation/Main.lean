import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisConjugation.ActionHomomorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisConjugation.ConjugatePlace

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Aux

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem red_cl {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {s : Sp Ω}
    (hs : s.IsSpecializationOver (k0 K k Ω)) {X Y : T.M} (hXY : ZarhinThetaJacobians.cl T X = ZarhinThetaJacobians.cl T Y) :
    ZarhinThetaJacobians.cl T (T.red s X) = ZarhinThetaJacobians.cl T (T.red s Y) := by
  rw [QuotientAddGroup.eq] at hXY ⊢
  have := (hT.o8 s hs).1 _ hXY
  simpa using this

theorem act_class_eq_of_fixes_pointField {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) (X : T.M)
    (hσ : ∀ a ∈ T.fl X, σ a = a) : act T σ (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T X := by
  rw [act_class₂ hT, QuotientAddGroup.eq]
  have := T.Λ.neg_mem (hT.o5e X σ hσ)
  simpa [sub_eq_add_neg, add_comm] using this

theorem algEquiv_inv_apply_of_fixed (σ : Ω ≃ₐ[K] Ω) {a : Ω} (ha : σ a = a) : σ⁻¹ a = a := by
  conv_lhs => rw [← ha]
  rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl

end Aux

theorem jacobianGaloisAuxiliaryA_of (hRS : JacobianGaloisActionStatementA) (hHm : ZarhinThetaJacobians.HomClosedUnderOperations) (hH0 : ZarhinThetaJacobians.H0) : JacobianGaloisAuxiliaryA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT h' T' hT' r E z hGc u hu
  set y : Fin r → T'.M := fun i => Quotient.out (u (ZarhinThetaJacobians.cl T (z i))) with hydef
  have hy : ∀ i, u (ZarhinThetaJacobians.cl T (z i)) = ZarhinThetaJacobians.cl T' (y i) := fun i => (Quotient.out_eq _).symm
  refine ⟨(⨆ i, T.fl (z i)) ⊔ (⨆ i, T'.fl (y i)),
    IntermediateField.fg_sup (IntermediateField.fg_iSup fun i => hT.o5a _)
      (IntermediateField.fg_iSup fun i => hT'.o5a _), ?_⟩
  intro σ hσ
  have hσz : ∀ i, ∀ a ∈ T.fl (z i), σ a = a := fun i a ha =>
    hσ a (le_sup_left (b := ⨆ i, T'.fl (y i)) ((le_iSup (fun i => T.fl (z i)) i) ha))
  have hσy : ∀ i, ∀ a ∈ T'.fl (y i), σ⁻¹ a = a := fun i a ha =>
    algEquiv_inv_apply_of_fixed σ (hσ a (le_sup_right (a := ⨆ i, T.fl (z i)) ((le_iSup (fun i => T'.fl (y i)) i) ha)))
  set v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T' := (GaloisActionAddHom hT' σ⁻¹).comp (u.comp (GaloisActionAddHom hT σ)) with hvdef
  have hvapp : ∀ x, v x = act T' σ⁻¹ (u (act T σ x)) := fun x => rfl
  have hv : v ∈ ZarhinThetaJacobians.Hom k T T' := by
    intro X X' hXX'
    set W := Quotient.out (u (ZarhinThetaJacobians.cl T (σ • X))) with hWdef
    have hW : u (ZarhinThetaJacobians.cl T (σ • X)) = ZarhinThetaJacobians.cl T' W := (Quotient.out_eq _).symm
    have hvX : ZarhinThetaJacobians.cl T' X' = ZarhinThetaJacobians.cl T' (σ⁻¹ • W) := by
      rw [← hXX', hvapp, act_class₂ hT, hW, act_class₂ hT']
    obtain ⟨hu1, hu2⟩ := hu (σ • X) W hW
    constructor
    · intro τ hτ
      have hτ' : ∀ c ∈ k0 K k Ω, (σ * τ * σ⁻¹) c = c := by
        intro c hc
        have h1 : σ⁻¹ c ∈ k0 K k Ω := algEquiv_apply_mem_baseField hU σ⁻¹ hc
        simp only [AlgEquiv.mul_apply]
        rw [hτ _ h1, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
      have h2 := hu1 (σ * τ * σ⁻¹) hτ'
      rw [hvapp, act_class₂ hT, ← mul_smul,
        show σ * τ = (σ * τ * σ⁻¹) * σ by group, mul_smul, h2, act_class₂ hT', ← mul_smul,
        show σ⁻¹ * (σ * τ * σ⁻¹) = τ * σ⁻¹ by group, mul_smul, ← act_class₂ hT' τ, ← hvX,
        act_class₂ hT']
    · intro s hs
      have hs' : (ConjugateSpecialisation σ s).IsSpecializationOver (k0 K k Ω) := fun c hc =>
        (conjugateSpecialisation_to_iff σ s c c).2 (hs _ (algEquiv_apply_mem_baseField hU σ.symm hc))
      have hR1 := hRS p K k Ω hp hU h T hT σ s (ConjugateSpecialisation σ s) hs
        (fun a b => conjugateSpecialisation_to_apply_iff σ s a b) X
      have hR2 := hRS p K k Ω hp hU h' T' hT' σ⁻¹ (ConjugateSpecialisation σ s) s hs'
        (fun a b => to_inv_iff_conjugateSpecialisation_to σ s a b) W
      have e1 : ZarhinThetaJacobians.cl T (σ • T.red s X) = ZarhinThetaJacobians.cl T (T.red (ConjugateSpecialisation σ s) (σ • X)) := by
        rw [QuotientAddGroup.eq]; simpa [sub_eq_neg_add] using hR1
      have e2 : ZarhinThetaJacobians.cl T' (σ⁻¹ • T'.red (ConjugateSpecialisation σ s) W) = ZarhinThetaJacobians.cl T' (T'.red s (σ⁻¹ • W)) := by
        rw [QuotientAddGroup.eq]; simpa [sub_eq_neg_add] using hR2
      rw [hvapp, act_class₂ hT, e1, hu2 (ConjugateSpecialisation σ s) hs', act_class₂ hT', e2,
        red_cl hT' hs hvX.symm]
  have hHm' := hHm p K k Ω hp hU h h' h' T T' T' hT hT' hT'
  have hnu : -u ∈ ZarhinThetaJacobians.Hom k T T' := (hHm'.1 u hu u hu).2
  have hw : v + -u ∈ ZarhinThetaJacobians.Hom k T T' := (hHm'.1 v hv (-u) hnu).1
  have hz : ∀ i, (v + -u) (ZarhinThetaJacobians.cl T (z i)) = 0 := by
    intro i
    rw [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, hvapp, act_class_eq_of_fixes_pointField hT σ _ (hσz i),
      hy i, act_class_eq_of_fixes_pointField hT' σ⁻¹ _ (hσy i), add_neg_cancel]
  have h0 := (hH0 p K k Ω hp hU h h' T T' hT hT' r E z 1 hGc hp.not_dvd_one).2.2.1 (v + -u) hw
    (by
      intro i y' hy'
      rw [hz i] at hy'
      have hmem : y' ∈ T'.Λ := (QuotientAddGroup.eq_zero_iff y').1 hy'.symm
      rw [hT'.o5c y' hmem]; exact bot_le)
  have hvu : v = u := add_neg_eq_zero.mp h0
  intro x
  have hx := DFunLike.congr_fun hvu x
  rw [hvapp] at hx
  rw [← hx, act_act_inv₄ hT']

end PadicSections.G.Mv
