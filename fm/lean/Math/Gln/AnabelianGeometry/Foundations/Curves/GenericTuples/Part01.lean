import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicSubfield

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem lift_apply_mem_FL (C : Cv K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : (∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a)) ∧ ∀ f ∈ C.F₀, (C.lift σ).σ f = f)
    {L L' : IntermediateField K Ω} (hLL : ∀ a ∈ L, σ a ∈ L') {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) :
    (C.lift σ).σ f ∈ C.FunctionSubfieldOver L' := by
  have hle : C.FunctionSubfieldOver L ≤ (C.FunctionSubfieldOver L').comap (C.lift σ).σ.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · show (C.lift σ).σ x ∈ C.FunctionSubfieldOver L'
      rw [hσ.2 x hx]
      exact Subfield.subset_closure (Or.inl hx)
    · show (C.lift σ).σ (algebraMap Ω C.F a) ∈ C.FunctionSubfieldOver L'
      rw [hσ.1 a]
      exact Subfield.subset_closure (Or.inr ⟨σ a, hLL a ha, rfl⟩)
  exact hle hf

theorem mem_iff_lift_mem_gp (C : Cv K Ω) (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) (f : C.F) :
    f ∈ V.1 ↔ (C.lift σ).σ f ∈ (C.gp σ V).1 := by
  simp [Cv.gp, B.HPlace.push, ValuationSubring.mem_comap]

theorem valuation_gp_lt_one_iff (C : Cv K Ω) (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) (x : C.F) :
    (C.gp σ V).1.valuation x < 1 ↔ V.1.valuation ((C.lift σ).σ.symm x) < 1 := by
  have h := B.HPlace.push_le_iff (C.lift σ) V 1 x
  simp only [map_one] at h
  unfold Cv.gp
  rw [← not_le, ← not_le, h]

theorem eq_of_valuation_sub_lt_one (C : Cv K Ω) (V : C.CurvePlace₂) {f : C.F} {a a' : Ω}
    (h : V.1.valuation (f - algebraMap Ω C.F a) < 1)
    (h' : V.1.valuation (f - algebraMap Ω C.F a') < 1) : a = a' := by
  by_contra hne
  apply not_valuation_algebraMap_lt_one C V (sub_ne_zero.2 (Ne.symm hne))
  have e : algebraMap Ω C.F (a' - a) = (f - algebraMap Ω C.F a) - (f - algebraMap Ω C.F a') := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')

theorem placeValue_gp_lift (C : Cv K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : (∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a)) ∧ ∀ f ∈ C.F₀, (C.lift σ).σ f = f) (V : C.CurvePlace₂) (f : C.F) :
    C.vl (C.gp σ V) ((C.lift σ).σ f) = σ (C.vl V f) := by
  have hsymm : ∀ b, (C.lift σ).σ.symm (algebraMap Ω C.F b) = algebraMap Ω C.F (σ.symm b) := by
    intro b
    apply (C.lift σ).σ.injective
    rw [RingEquiv.apply_symm_apply, hσ.1, AlgEquiv.apply_symm_apply]
  have key : ∀ b, (C.gp σ V).1.valuation ((C.lift σ).σ f - algebraMap Ω C.F b) < 1 ↔
      V.1.valuation (f - algebraMap Ω C.F (σ.symm b)) < 1 := by
    intro b
    rw [valuation_gp_lt_one_iff, map_sub, RingEquiv.symm_apply_apply, hsymm]
  unfold Cv.vl
  by_cases h : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1
  · have h' : ∃ b : Ω, (C.gp σ V).1.valuation ((C.lift σ).σ f - algebraMap Ω C.F b) < 1 :=
      ⟨σ h.choose, by rw [key, AlgEquiv.symm_apply_apply]; exact h.choose_spec⟩
    rw [dif_pos h, dif_pos h']
    have e := eq_of_valuation_sub_lt_one C V ((key _).1 h'.choose_spec) h.choose_spec
    have e2 := congrArg σ e
    rw [AlgEquiv.apply_symm_apply] at e2
    exact e2
  · have h' : ¬ ∃ b : Ω, (C.gp σ V).1.valuation ((C.lift σ).σ f - algebraMap Ω C.F b) < 1 := by
      rintro ⟨b, hb⟩
      exact h ⟨σ.symm b, (key b).1 hb⟩
    rw [dif_neg h, dif_neg h', map_zero]

end PadicSections.G.ThetaVarieties
