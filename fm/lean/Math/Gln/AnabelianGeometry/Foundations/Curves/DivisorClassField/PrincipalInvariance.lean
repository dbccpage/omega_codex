import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.RiemannRochShift

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.FieldOfClassZero

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem ell_add (C : Cv K Ω) {y : C.Dv} (hy : y ∈ B.Prin Ω C.F) (D : C.Dv) :
    C.ℓ (D + y) = C.ℓ D := by
  obtain ⟨f, hf, hD⟩ := hy
  unfold Cv.ℓ
  rw [RiemannRochSpaceTranslate.riemannRochSpace_add_principal hf hD, RiemannRochSpaceTranslate.finrank_map (inv_ne_zero hf)]

theorem rX_add_principal (C : Cv K Ω) {y : C.Dv} (hy : y ∈ B.Prin Ω C.F) (X : C.Dv) :
    C.rX (X + y) = C.rX X := by
  unfold Cv.rX
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  rw [show X + y + C.nInf r = (X + C.nInf r) + y by abel, ell_add C hy]

theorem UX_add_principal (C : Cv K Ω) {y : C.Dv} (hy : y ∈ B.Prin Ω C.F) (X : C.Dv) :
    C.RiemannRochProductSpace (X + y) = C.RiemannRochProductSpace X := by
  have hr := rX_add_principal C hy X
  obtain ⟨f, hf, hD⟩ := hy
  unfold Cv.RiemannRochProductSpace
  rw [hr, show X + y + C.nInf (C.rX X) = (X + C.nInf (C.rX X)) + y by abel,
    show C.nInf (3 * (C.g : ℤ) - C.rX X) - (X + y) = (C.nInf (3 * (C.g : ℤ) - C.rX X) - X) + -y by abel,
    RiemannRochSpaceTranslate.riemannRochSpace_add_principal hf hD, RiemannRochSpaceTranslate.riemannRochSpace_add_principal (inv_ne_zero hf) (RiemannRochSpaceTranslate.isDiv_inv hD)]
  exact RiemannRochSpaceTranslate.mul_map (by rw [inv_inv, inv_mul_cancel₀ hf]) _ _

theorem divisorClassField_add_principal (C : Cv K Ω) {y : C.Dv} (hy : y ∈ B.Prin Ω C.F) (X : C.Dv) :
    C.fl (X + y) = C.fl X := by
  unfold Cv.fl; rw [UX_add_principal C hy X]

theorem one_mem_zero (C : Cv K Ω) : (1 : C.F) ∈ B.LSp (0 : C.Dv) := by
  rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅]
  intro V t ht
  simp

theorem divisorClassField_zero (C : Cv K Ω) (hC : C.IsCurveModel) : C.fl 0 = ⊥ := by
  have hfin : ∀ D : C.Dv, FiniteDimensional Ω (B.LSp D) := fun D => ((hC.2.1).1 D).1
  have hr : C.rX 0 = 0 := by
    unfold Cv.rX
    refine Nat.sInf_eq_zero.2 (Or.inl ?_)
    show C.ℓ (0 + C.nInf ((0 : ℕ) : ℤ)) ≠ 0
    have : (0 : C.Dv) + C.nInf ((0 : ℕ) : ℤ) = 0 := by simp [Cv.nInf]
    rw [this]
    unfold Cv.ℓ
    haveI := hfin 0
    intro h0
    have := (Submodule.finrank_eq_zero).1 h0
    have h1 := one_mem_zero C
    rw [this, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hU : C.RiemannRochProductSpace 0 = B.LSp (C.nInf (3 * (C.g : ℤ))) := by
    unfold Cv.RiemannRochProductSpace
    rw [hr]
    simp only [zero_add, Nat.cast_zero, sub_zero]
    have e0 : C.nInf 0 = 0 := by simp [Cv.nInf]
    rw [e0]
    apply le_antisymm
    · refine Submodule.mul_le.2 fun a ha b hb => ?_
      rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅] at ha hb ⊢
      intro V t ht
      have h1 := ha V t ht
      have h2 := hb V t ht
      simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at h1
      rw [map_mul]
      calc V.1.valuation a * V.1.valuation b ≤ 1 * V.1.valuation b := mul_le_mul_left h1 _
        _ ≤ _ := by rw [one_mul]; exact h2
    · intro b hb
      simpa using Submodule.mul_mem_mul (one_mem_zero C) hb
  have hsp := hC.2.2.2.2.2.2.2.2.2.2 (3 * C.g)
  push_cast at hsp
  refine le_antisymm (sInf_le ?_) bot_le
  show C.RiemannRochProductSpace 0 = Submodule.span Ω ((C.RiemannRochProductSpace 0 : Set C.F) ∩ C.RationalRiemannRochSpan ⊥)
  rw [hU]
  refine le_antisymm (hsp.le.trans (Submodule.span_mono ?_)) (Submodule.span_le.2 fun x hx => hx.1)
  rintro x ⟨hx, h0⟩
  refine ⟨hx, 1, fun _ => 1, fun _ => x, fun _ => (⊥ : IntermediateField K Ω).one_mem,
    fun _ => ⟨h0, by simpa using hx⟩, by simp⟩

theorem divisorClassFieldSecondClause_holds : DivisorClassFieldSecondClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC X hX y hy
  refine ⟨divisorClassField_add_principal C hy X, ?_⟩
  have := divisorClassField_add_principal C hy 0
  rw [zero_add] at this
  rw [this, divisorClassField_zero C hC]

end PadicSections.G.ThetaVarieties.FieldOfClassZero
