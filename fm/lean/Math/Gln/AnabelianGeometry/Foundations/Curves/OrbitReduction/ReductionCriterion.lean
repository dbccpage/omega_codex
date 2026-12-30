import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ValuationReductionCriterion

open PadicSections.B PadicSections.G.ThetaVarieties

theorem val_lt_one_iff {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : A.valuation x ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hx
    constructor
    · intro h; exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
    · intro h; exact (one_lt_inv_iff₀.mp h).2

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem value_eq_of_valuation_sub_lt_one₄ {V : C.CurvePlace₂} {f : C.F} {c : Ω} (h : V.1.valuation (f - algebraMap Ω C.F c) < 1) :
    C.vl V f = c := by
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨c, h⟩
  unfold Cv.vl
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  set c' := Classical.choose hex
  by_contra hne
  have hd : V.1.valuation (algebraMap Ω C.F (c - c')) < 1 := by
    have : algebraMap Ω C.F (c - c') = (f - algebraMap Ω C.F c') - (f - algebraMap Ω C.F c) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs h)
  rw [val_lt_one_iff] at hd
  rcases hd with hd | hd
  · apply hne
    have := (algebraMap Ω C.F).injective (hd.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · apply hd
    rw [← map_inv₀]
    exact V.2.1 _

theorem red_iff {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) {G : Type} [Field G]
    (j' : G →+* C.F) (hj : ∀ f, j' f ∈ C.FunctionSubfieldOver L0) (X : C.CurvePlace₂) (v : ValuationSubring G)
    (hv : (rp X).1.comap j' = v) (φ : G →+* Ω) (hφ : ∀ f, j' f ∈ X.1 ∧ φ f = C.vl X (j' f)) :
    ∀ f, φ f ∈ s.w ↔ f ∈ v := by
  obtain ⟨-, -, -, h4, -, h6, -, h8, -⟩ := hR
  intro f
  constructor
  · intro hf
    by_contra hfv
    have hf0 : f ≠ 0 := by rintro rfl; exact hfv v.zero_mem
    have hfi : f⁻¹ ∈ v := (v.mem_or_inv_mem f).resolve_left hfv
    have hy1 : j' f⁻¹ ∈ (rp X).1 := by rw [← hv] at hfi; exact hfi
    have hy2 : j' f ∉ (rp X).1 := by rw [← hv] at hfv; exact hfv
    have hlt : (rp X).1.valuation (j' f⁻¹ - algebraMap Ω C.F 0) < 1 := by
      rw [map_zero, sub_zero, val_lt_one_iff, map_inv₀, inv_inv]
      exact Or.inr hy2
    have hz := value_eq_of_valuation_sub_lt_one₄ C hlt
    obtain ⟨hu, hrd⟩ := h4 (j' f⁻¹) (hj _)
    have hall : ∀ x, rp x = rp X → (((⟨j' f⁻¹, hu⟩ : u) : C.F)) ∈ x.1 := by
      intro x hx
      exact (h6 x (j' f⁻¹) (hj _) (by rw [hx]; exact hy1)).1
    obtain ⟨-, hto⟩ := h8 ⟨j' f⁻¹, hu⟩ (rp X) hall
    obtain ⟨hm, hρ⟩ := hto X rfl
    simp only [hrd] at hρ
    rw [hz] at hρ
    have hφi : C.vl X (j' f⁻¹) = (φ f)⁻¹ := by rw [← (hφ f⁻¹).2, map_inv₀]
    have hφ0 : φ f ≠ 0 := by
      intro h0; exact hf0 (φ.injective (h0.trans (map_zero _).symm))
    have hunit : IsUnit (⟨C.vl X (j' f⁻¹), hm⟩ : s.w) := by
      refine IsUnit.of_mul_eq_one (⟨φ f, hf⟩ : s.w) ?_
      apply Subtype.ext
      change C.vl X (j' f⁻¹) * φ f = 1
      rw [hφi, inv_mul_cancel₀ hφ0]
    have := s.loc
    have hu2 := hunit.map s.ρ
    rw [hρ] at hu2
    exact not_isUnit_zero hu2
  · intro hf
    have hy : j' f ∈ (rp X).1 := by rw [← hv] at hf; exact hf
    rw [(hφ f).2]
    exact (h6 X (j' f) (hj f) hy).2

end PadicSections.G.ValuationReductionCriterion
