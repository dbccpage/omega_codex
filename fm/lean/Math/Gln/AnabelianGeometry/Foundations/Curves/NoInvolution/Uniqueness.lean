import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ThetaDivisorPush
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ComposedMorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CurveAutomorphismUniqueness

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_generic_point₂ (hGv : GenericValuesStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) :
    ∃ P : C.CurvePlace₂, C.IsGenericPointOver (k0 k k Ω) P := by
  have halg : Algebra.IsAlgebraic k (k0 k k Ω) := by
    constructor
    intro x
    obtain ⟨c, hc⟩ := (AlgHom.mem_fieldRange).1 x.2
    have e : x = algebraMap k (k0 k k Ω) c := Subtype.ext hc.symm
    rw [e]; exact isAlgebraic_algebraMap c
  exact (hGv p k k Ω hp hU C hC (k0 k k Ω)).1 (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)

theorem mul_mem_rationalAutomorphisms {C : Cv k Ω} {γ δ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) (hδ : δ ∈ RationalAutomorphisms k C) :
    γ * δ ∈ RationalAutomorphisms k C := fun f => (hδ f).trans (hγ (δ f))

theorem inv_mem_au {C : Cv k Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) : γ⁻¹ ∈ RationalAutomorphisms k C := by
  intro f
  have := hγ (γ⁻¹ f)
  rw [show γ (γ⁻¹ f) = f from AlgEquiv.apply_symm_apply γ f] at this
  exact this.symm

theorem push_mul {C : Cv k Ω} (γ δ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) :
    B.HPlace.push (ka (γ * δ)) V = B.HPlace.push (ka γ) (B.HPlace.push (ka δ) V) := by
  apply Subtype.ext
  ext x
  simp [B.HPlace.push, ka, ValuationSubring.mem_comap]
  rfl

theorem aut_eq_of_nsmul_sum_const (hGv : GenericValuesStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    {T : ThetaVarietyData k Ω} {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hI : I1 k C T π) {γ₁ γ₂ : C.F ≃ₐ[Ω] C.F}
    (h₁ : γ₁ ∈ RationalAutomorphisms k C) (h₂ : γ₂ ∈ RationalAutomorphisms k C) {N : ℕ} (hN : N ≠ 0) {c₁ c₂ : ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hc₁ : ∀ V, N • (π V + π (B.HPlace.push (ka γ₁) V)) = c₁)
    (hc₂ : ∀ V, N • (π V + π (B.HPlace.push (ka γ₂) V)) = c₂) : γ₁ = γ₂ := by
  set τ := γ₁ * γ₂⁻¹ with hτ
  have hτA : τ ∈ RationalAutomorphisms k C := mul_mem_rationalAutomorphisms h₁ (inv_mem_au h₂)
  have key : ∀ V, N • π (B.HPlace.push (ka τ) V) = N • π V + (c₁ - c₂) := by
    intro V
    rw [hτ, push_mul]
    set W := B.HPlace.push (ka γ₂⁻¹) V
    have hW : B.HPlace.push (ka γ₂) W = V := place_push_push_inv₂ γ₂ V
    have e1 := hc₁ W
    have e2 := hc₂ W
    rw [hW] at e2
    rw [← e1, ← e2, smul_add, smul_add]
    abel
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  obtain ⟨hI1, hI2⟩ := hI (N : ℤ) hn
  have ht : c₁ - c₂ = 0 := hI2 (c₁ - c₂) (fun V => ⟨B.HPlace.push (ka τ) V, by
    rw [natCast_zsmul, natCast_zsmul, key]⟩)
  simp only [ht, add_zero] at key
  obtain ⟨P, hP⟩ := exists_generic_point₂ hGv hp hU hC
  have hτP : B.HPlace.push (ka τ) P = P :=
    hI1 P _ hP (by rw [natCast_zsmul, natCast_zsmul, key])
  obtain ⟨-, hGvL⟩ := hGv p k k Ω hp hU C hC (k0 k k Ω)
  obtain ⟨hreg, huniq, -⟩ := hGvL P
  have hfix : ∀ f ∈ C.FunctionSubfieldOver (k0 k k Ω), τ f = f := by
    intro f hf
    have hτf : τ f ∈ C.FunctionSubfieldOver (k0 k k Ω) := (hτA f).1 hf
    have hvl : C.vl P (τ f) = C.vl P f := by
      have := vl_push_eq_vl_symm τ P (τ f)
      rw [hτP, AlgEquiv.symm_apply_apply] at this
      exact this
    have ha : C.vl P f ∈ C.ptF (k0 k k Ω) P :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, hf, (hreg.1 hP) f hf, rfl⟩)
    obtain ⟨f₀, -, hu⟩ := (huniq hP (C.vl P f) ha).1
    exact (hu (τ f) ⟨hτf, hvl⟩).trans (hu f ⟨hf, rfl⟩).symm
  have hone : τ = 1 := by
    ext x
    have hx : x ∈ C.FunctionSubfieldOver ⊤ := by rw [hC.2.2.2.2.1]; trivial
    have hle : C.FunctionSubfieldOver ⊤ ≤ RingHom.eqLocusField τ.toRingEquiv.toRingHom (RingHom.id _) := by
      unfold Cv.FunctionSubfieldOver
      apply Subfield.closure_le.2
      rintro y (hy | ⟨a, -, rfl⟩)
      · apply hfix
        exact Subfield.subset_closure (Or.inl hy)
      · change τ (algebraMap Ω C.F a) = algebraMap Ω C.F a
        exact τ.commutes a
    exact hle hx
  rw [hτ] at hone
  exact mul_inv_eq_one.1 hone

end CurveAutomorphismUniqueness

end PadicSections.G.Mv
