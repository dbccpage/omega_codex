import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.UnitOfPlace

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem const_mem_functionSubfieldOver (L : IntermediateField K Ω) {c : Ω} (hc : c ∈ L) :
    algebraMap Ω C.F c ∈ C.FunctionSubfieldOver L :=
  Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)

theorem generic_place_iff_forall_mem (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L : IntermediateField K Ω)
    (V : C.CurvePlace₂) : C.IsGenericPointOver L V ↔ ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 := by
  constructor
  · intro hG f hf
    by_contra hfP
    obtain ⟨hi, hv⟩ := C.inv_mem_and_placeValue_inv_eq_zero_of_notMem hF hΩ V hfP
    refine hG f⁻¹ (inv_mem hf) ?_ ⟨hi, 0, IntermediateField.zero_mem _, ?_⟩
    · rintro ⟨c, hc, hce⟩
      have h1 : c = 0 := by
        have := C.placeValue_algebraMap₂ hF hΩ V c
        rw [hce, hv] at this
        exact this.symm
      rw [h1, map_zero] at hce
      apply hfP
      rw [inv_eq_zero.1 hce.symm]
      exact V.1.zero_mem
    · have := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hi
      rwa [hv] at this
  · intro hsub f hf hfn ⟨_, c, hc, hlt⟩
    have hg : f - algebraMap Ω C.F c ∈ C.FunctionSubfieldOver L := sub_mem hf (C.const_mem_functionSubfieldOver L hc)
    have hg0 : f - algebraMap Ω C.F c ≠ 0 := by
      intro h
      exact hfn ⟨c, hc, (sub_eq_zero.1 h).symm⟩
    have hgi := hsub _ (inv_mem hg)
    have h1 : V.1.valuation (f - algebraMap Ω C.F c)⁻¹ ≤ 1 := (V.1.valuation_le_one_iff _).2 hgi
    have h2 := map_mul V.1.valuation (f - algebraMap Ω C.F c)⁻¹ (f - algebraMap Ω C.F c)
    rw [inv_mul_cancel₀ hg0, map_one] at h2
    have h3 : V.1.valuation (f - algebraMap Ω C.F c)⁻¹ * V.1.valuation (f - algebraMap Ω C.F c) ≤
        1 * V.1.valuation (f - algebraMap Ω C.F c) := mul_le_mul_left h1 _
    rw [← h2, one_mul] at h3
    exact absurd hlt (not_lt.2 h3)

theorem eq_of_placeValue_eq_of_generic_place (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L : IntermediateField K Ω)
    (V : C.CurvePlace₂) (hG : C.IsGenericPointOver L V) {f g : C.F} (hf : f ∈ C.FunctionSubfieldOver L) (hg : g ∈ C.FunctionSubfieldOver L)
    (he : C.vl V f = C.vl V g) : f = g := by
  have hsub := (C.generic_place_iff_forall_mem hF hΩ L V).1 hG
  have hfg : f - g ∈ C.FunctionSubfieldOver L := sub_mem hf hg
  have hfgP : f - g ∈ V.1 := hsub _ hfg
  have hv : C.vl V (f - g) = 0 := by
    rw [sub_eq_add_neg, C.placeValue_add₂ hF hΩ V (hsub f hf) (V.1.neg_mem _ (hsub g hg)),
      C.placeValue_neg₂ hF hΩ V (hsub g hg), he, add_neg_cancel]
  by_contra hne
  by_cases hc : f - g ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, _, hce⟩ := hc
    have : c = 0 := by
      have := C.placeValue_algebraMap₂ hF hΩ V c
      rw [hce, hv] at this
      exact this.symm
    rw [this, map_zero] at hce
    exact hne (sub_eq_zero.1 hce.symm)
  · refine hG _ hfg hc ⟨hfgP, 0, IntermediateField.zero_mem _, ?_⟩
    have := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V hfgP
    rwa [hv] at this

theorem mem_of_algebraMap_mem_functionSubfieldOver (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    {a : Ω} (ha : algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L) : a ∈ L := by
  obtain ⟨π, hπ⟩ : ∃ π : Module.Dual L Ω, π 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff L (1 : Ω)).1 hcon)
  set π' : Module.Dual L Ω := (π 1)⁻¹ • π with hπ'
  have h1 : π' 1 = 1 := by
    rw [hπ', LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hπ]
  have hx : ∀ i, (![1, algebraMap Ω C.F a] : Fin 2 → C.F) i ∈ C.FunctionSubfieldOver L := by
    intro i
    fin_cases i
    · exact one_mem _
    · exact ha
  have h0 : ∑ i, (![a, -1] : Fin 2 → Ω) i • (![1, algebraMap Ω C.F a] : Fin 2 → C.F) i = 0 := by
    simp [Fin.sum_univ_two, Algebra.smul_def]
  have h2 := hLD π' 2 _ _ hx h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h2
  rw [map_neg, h1, Algebra.smul_def, Algebra.smul_def, mul_one] at h2
  have h3 : algebraMap Ω C.F ((π' a : L) : Ω) = algebraMap Ω C.F a := by
    have h4 := eq_neg_of_add_eq_zero_left h2
    rw [h4]
    simp
  rw [← (algebraMap Ω C.F).injective h3]
  exact (π' a).2

end Cv

end PadicSections.G.ThetaVarieties
