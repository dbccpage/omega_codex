import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.GeneralCase

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem lift_mem_of_mem_functionsOver_bot {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (C : Cv K Ω) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (E : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F)
    (hDw : ∀ a ∈ E, a ∈ s.w → D a ∈ s.w) (hLf : IsDerivationLiftToFunctions C E D δ) (hF0 : ∀ f ∈ C.F₀, δ f ∈ u) :
    ∀ f ∈ C.FunctionSubfieldOver ⊥, δ f ∈ u := by
  obtain ⟨hder, hconst⟩ := hLf
  have hE : ∀ {y}, y ∈ C.FunctionSubfieldOver ⊥ → y ∈ C.FunctionSubfieldOver E := fun hy => FL_monotone_of_le C bot_le hy
  have hu : ∀ {y}, y ∈ C.FunctionSubfieldOver ⊥ → y ∈ u := fun hy =>
    (hR.2.2.2.1 _ (FL_monotone_of_le C (bot_le : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω) hy)).1
  have hδ0 : δ 0 = 0 := by
    have := (hder 0 (Subfield.zero_mem _) 0 (Subfield.zero_mem _)).2.1
    simp only [add_zero] at this
    linear_combination -this
  have hδ1 : δ 1 = 0 := by
    have := (hder 1 (Subfield.one_mem _) 1 (Subfield.one_mem _)).2.2
    simp only [mul_one, one_mul] at this
    linear_combination -this
  have hwu : ∀ a : Ω, a ∈ s.w → algebraMap Ω C.F a ∈ u := by
    intro a ha; have h1 := hR.1; rw [← h1] at ha; exact ha
  intro f hf
  refine Subfield.closure_induction (p := fun y _ => δ y ∈ u) ?_ ?_ ?_ ?_ ?_ ?_ hf
  · intro y hy
    rcases hy with hy | ⟨a, ha, rfl⟩
    · exact hF0 y hy
    · have haE : a ∈ E := (bot_le : (⊥ : IntermediateField K Ω) ≤ E) ha
      have hak : a ∈ k0 K k Ω := (bot_le : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω) ha
      obtain ⟨haw, -⟩ := hs a hak
      rw [hconst a haE]; exact hwu _ (hDw a haE haw)
  · rw [hδ1]; exact u.zero_mem
  · intro x y hx hy hδx hδy
    rw [(hder x (hE hx) y (hE hy)).2.1]; exact u.add_mem _ _ hδx hδy
  · intro x hx hδx
    have h := (hder x (hE hx) (-x) (hE (Subfield.neg_mem _ hx))).2.1
    rw [add_neg_cancel, hδ0] at h
    have : δ (-x) = - δ x := by linear_combination -h
    rw [this]; exact u.neg_mem _ hδx
  · intro x hx hδx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, hδ0]; exact u.zero_mem
    have hxi : x⁻¹ ∈ C.FunctionSubfieldOver ⊥ := Subfield.inv_mem _ hx
    have h := (hder x (hE hx) x⁻¹ (hE hxi)).2.2
    rw [mul_inv_cancel₀ hx0, hδ1] at h
    have : δ x⁻¹ = -(x⁻¹ * x⁻¹) * δ x := by
      calc δ x⁻¹ = (x⁻¹ * x) * δ x⁻¹ := by rw [inv_mul_cancel₀ hx0, one_mul]
        _ = x⁻¹ * (x * δ x⁻¹) := by ring
        _ = x⁻¹ * (-(x⁻¹ * δ x)) := by rw [show x * δ x⁻¹ = -(x⁻¹ * δ x) by linear_combination -h]
        _ = -(x⁻¹ * x⁻¹) * δ x := by ring
    rw [this]
    exact u.mul_mem _ _ (u.neg_mem _ (u.mul_mem _ _ (hu hxi) (hu hxi))) hδx
  · intro x y hx hy hδx hδy
    rw [(hder x (hE hx) y (hE hy)).2.2]
    exact u.add_mem _ _ (u.mul_mem _ _ (hu hx) hδy) (u.mul_mem _ _ (hu hy) hδx)

end PadicSections.G.Mv
