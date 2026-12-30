import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem placeValue_eq_of_valuation_sub_lt_one {V : C.CurvePlace₂} {f : C.F} {a : Ω}
    (h : V.1.valuation (f - algebraMap Ω C.F a) < 1) : C.vl V f = a := by
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨a, h⟩
  have hb : V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
    unfold Cv.vl; rw [dif_pos hex]; exact Classical.choose_spec hex
  by_contra hne
  have hd : C.vl V f - a ≠ 0 := sub_ne_zero.2 hne
  have e : algebraMap Ω C.F (C.vl V f - a) =
      (f - algebraMap Ω C.F a) - (f - algebraMap Ω C.F (C.vl V f)) := by
    rw [map_sub]; ring
  have h1 := curve_valuation_algebraMap_eq_one V hd
  rw [e] at h1
  have h2 := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h hb)
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem placeValue_mul (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {π : C.F} (hπ : B.IsUnif V π) {f g : C.F}
    (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f * g) = C.vl V f * C.vl V g := by
  apply placeValue_eq_of_valuation_sub_lt_one
  have h1 := valuation_sub_placeValue_lt_one₅ hc hπ hf
  have h2 := valuation_sub_placeValue_lt_one₅ hc hπ hg
  have e : f * g - algebraMap Ω C.F (C.vl V f * C.vl V g) =
      (f - algebraMap Ω C.F (C.vl V f)) * g + algebraMap Ω C.F (C.vl V f) *
        (g - algebraMap Ω C.F (C.vl V g)) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff g).2 hg)) h1
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (curve_valuation_const_le_one V _)) h2

theorem placeValue_one₂ (V : C.CurvePlace₂) : C.vl V 1 = 1 := by
  apply placeValue_eq_of_valuation_sub_lt_one
  rw [map_one, sub_self, map_zero]
  exact zero_lt_one

theorem specializesTo_placeValue_of_mem {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) (V : C.CurvePlace₂) :
    ∀ f ∈ C.FunctionSubfieldOver L0, f ∈ (rp V).1 → f ∈ V.1 ∧ s.SpecializesTo₂ (C.vl V f) (C.vl (rp V) f) := by
  obtain ⟨-, -, -, h4, -, h6, -, h8, -⟩ := hR
  intro f hfL hfW
  refine ⟨(h6 V f hfL hfW).1, ?_⟩
  obtain ⟨hfu, hrdf⟩ := h4 f hfL
  have := (h8 ⟨f, hfu⟩ (rp V) fun x hx => (h6 x f hfL (by rw [hx]; exact hfW)).1).2 V rfl
  simp only [hrdf] at this
  exact this

theorem placeReduction_eq_of_values_specialize (hc : C.HasLaurentCoefficients) (hunif : ∀ V : C.CurvePlace₂, ∃ π : C.F, B.IsUnif V π)
    (hsep : ∀ V W : C.CurvePlace₂, (∀ f ∈ C.F₀, f ∈ W.1 → f ∈ V.1 ∧ C.vl V f = C.vl W f) → V = W)
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) (V W : C.CurvePlace₂)
    (hW : ∀ f ∈ C.FunctionSubfieldOver L0, f ∈ W.1 → f ∈ V.1 ∧ s.SpecializesTo₂ (C.vl V f) (C.vl W f)) : rp V = W := by
  apply hsep
  intro f hf0 hfW
  have hfL : f ∈ C.FunctionSubfieldOver L0 := Subfield.subset_closure (Or.inl hf0)
  obtain ⟨hfV, hwf, hρf⟩ := hW f hfL hfW
  have hfW' : f ∈ (rp V).1 := by
    by_contra hn
    have hf0' : f ≠ 0 := fun h => hn (h ▸ (rp V).1.zero_mem)
    have hinv : f⁻¹ ∈ (rp V).1 := ((rp V).1.mem_or_inv_mem f).resolve_left hn
    have hinvL : f⁻¹ ∈ C.FunctionSubfieldOver L0 := (C.FunctionSubfieldOver L0).inv_mem hfL
    have hlt : (rp V).1.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      have : 1 < (rp V).1.valuation f := by
        rw [← not_le, (rp V).1.valuation_le_one_iff]; exact hn
      exact inv_lt_one_of_one_lt₀ this
    have hv0 : C.vl (rp V) f⁻¹ = 0 := by
      apply placeValue_eq_of_valuation_sub_lt_one; rw [map_zero, sub_zero]; exact hlt
    obtain ⟨hinvV, hwi, hρi⟩ := specializesTo_placeValue_of_mem hR V f⁻¹ hinvL hinv
    rw [hv0] at hρi
    obtain ⟨π, hπ⟩ := hunif V
    have hm := placeValue_mul hc hπ hfV hinvV
    rw [mul_inv_cancel₀ hf0', placeValue_one₂] at hm
    have h1 : s.ρ ⟨C.vl V f * C.vl V f⁻¹, s.w.mul_mem _ _ hwf hwi⟩ = 1 := by
      have : (⟨C.vl V f * C.vl V f⁻¹, s.w.mul_mem _ _ hwf hwi⟩ : s.w) = 1 := Subtype.ext hm.symm
      rw [this, map_one]
    have h2 : s.ρ ⟨C.vl V f * C.vl V f⁻¹, s.w.mul_mem _ _ hwf hwi⟩ =
        s.ρ ⟨_, hwf⟩ * s.ρ ⟨_, hwi⟩ := by
      rw [← map_mul]; rfl
    rw [h2, hρi, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨hfW', ?_⟩
  obtain ⟨-, hw2, hρ2⟩ := specializesTo_placeValue_of_mem hR V f hfL hfW'
  rw [← hρ2, ← hρf]

end Cv

end PadicSections.G.ThetaVarieties
