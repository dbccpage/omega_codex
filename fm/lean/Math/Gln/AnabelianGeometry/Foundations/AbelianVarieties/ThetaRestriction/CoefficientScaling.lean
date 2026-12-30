import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ConstantValueCoefficient

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem val_const (V : C.CurvePlace₂) {c : Ω} (hc : c ≠ 0) : V.1.valuation (algebraMap Ω C.F c) = 1 := by
  have hc' : algebraMap Ω C.F c ≠ 0 := (map_ne_zero _).2 hc
  have hle : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have hle' : V.1.valuation (algebraMap Ω C.F c)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have hpos : 0 < V.1.valuation (algebraMap Ω C.F c) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc')
  rw [map_inv₀, inv_le_one₀ hpos] at hle'
  exact le_antisymm hle hle'

theorem placeValue_algebraMap₆ (V : C.CurvePlace₂) (c : Ω) : C.vl V (algebraMap Ω C.F c) = c := by
  unfold Cv.vl
  have hex : ∃ a : Ω, V.1.valuation (algebraMap Ω C.F c - algebraMap Ω C.F a) < 1 := ⟨c, by simp⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  by_contra hne
  have h1 : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [← map_sub, val_const V h1] at hs
  exact lt_irrefl _ hs

theorem placeValue_zero₄ (V : C.CurvePlace₂) : C.vl V 0 = 0 := by
  simpa using placeValue_algebraMap₆ (C := C) V 0

theorem to_fun {s : Sp Ω} {a b b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a b') : b = b' := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  rfl

def sp1 (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := ha.ne_zero
    refine ⟨⟨a, ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩, ?_, ?_⟩, rfl⟩ <;>
      apply Subtype.ext <;> simp [h0]⟩

theorem trivialSpecialization_self (a : Ω) : (sp1 Ω).SpecializesTo₂ a a := ⟨ValuationSubring.mem_top _, rfl⟩

section Ld

variable (V : C.CurvePlace₂) (t : C.F)
  (hLd : ∀ (f f' : C.F) (m m' : ℤ), V.1.valuation f ≤ V.1.valuation t ^ (-m) →
      V.1.valuation f' ≤ V.1.valuation t ^ (-m') →
      C.cf V t (m + m') (f * f') = C.cf V t m f * C.cf V t m' f' ∧ C.cf V t m f = C.vl V (f * t ^ m))

include hLd

theorem laurentCoeff_zero₄ (m : ℤ) : C.cf V t m 0 = 0 := by
  rw [(hLd 0 0 m 0 (by simp) (by simp)).2, zero_mul, placeValue_zero₄]

theorem laurentCoeff_algebraMap_mul_mul (c : Ω) {φ H : C.F} (m : ℤ) (hφ : φ ∈ V.1)
    (hH : V.1.valuation H ≤ V.1.valuation t ^ (-m)) :
    C.cf V t m (algebraMap Ω C.F c * (φ * H)) = c * C.vl V φ * C.cf V t m H := by
  have hφ' : V.1.valuation φ ≤ V.1.valuation t ^ (-(0 : ℤ)) := by
    simpa using (V.1.valuation_le_one_iff _).2 hφ
  have hc' : V.1.valuation (algebraMap Ω C.F c) ≤ V.1.valuation t ^ (-(0 : ℤ)) := by
    simpa using (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have hφH : V.1.valuation (φ * H) ≤ V.1.valuation t ^ (-m) := by
    rw [map_mul]
    calc V.1.valuation φ * V.1.valuation H ≤ 1 * V.1.valuation t ^ (-m) :=
          mul_le_mul' (by simpa using hφ') hH
      _ = _ := one_mul _
  have e1 := (hLd _ _ 0 m hc' hφH).1
  have e2 := (hLd _ _ 0 m hφ' hH).1
  have e3 := (hLd _ _ 0 m hc' hφH).2
  have e4 := (hLd _ _ 0 m hφ' hH).2
  rw [zero_add] at e1 e2
  rw [e1, e2, e3, e4, zpow_zero, mul_one, mul_one, placeValue_algebraMap₆]
  ring

end Ld

end ConstantValueCoefficient

end PadicSections.G.ThetaVarieties
