import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.LeadingCoefficient
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ConstantOfTrivialDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {V : C.CurvePlace₂} {t : C.F}

theorem valuation_eq_of_coeff_ne_zero (ht : B.IsUnif V t)
    (hN : ∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔
      ∀ j, N < j → C.cf V t j f = 0))
    (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : B.HDiv Ω C.F, B.IsDivOf Ω C.F f D)
    {f : C.F} {m : ℤ} (hf : V.1.valuation f ≤ V.1.valuation t ^ (-m)) (hc : C.cf V t m f ≠ 0) :
    V.1.valuation f = V.1.valuation t ^ (-m) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hc ((hN 0 (m - 1)).1 (by rw [map_zero]; exact zero_le) m (by omega))
  obtain ⟨D, hD⟩ := hdiv f hf0
  have hv := hD V t ht
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  have h1 : V.1.valuation t < 1 := ht.1
  rw [hv] at hf ⊢
  rw [zpow_le_zpow_iff_right_of_lt_one₀ h0 h1] at hf
  rcases eq_or_lt_of_le hf with h | h
  · rw [h]
  · exfalso
    apply hc
    apply (hN f (m - 1)).1 _ m (by omega)
    rw [hv, zpow_le_zpow_iff_right_of_lt_one₀ h0 h1]
    omega

theorem valuation_div_eq_one_and_constCoeff (ht : B.IsUnif V t) (hE : ∀ f : C.F, ∃! a : ℤ → Ω, C.IsExp V t f a)
    (hL : ∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f')
    (hN : ∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔
      ∀ j, N < j → C.cf V t j f = 0))
    (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : B.HDiv Ω C.F, B.IsDivOf Ω C.F f D)
    {f g : C.F} {m : ℤ} (hf : V.1.valuation f ≤ V.1.valuation t ^ (-m)) (hfc : C.cf V t m f ≠ 0)
    (hg : V.1.valuation g ≤ V.1.valuation t ^ (-m)) (hgc : C.cf V t m g ≠ 0) :
    V.1.valuation (g / f) = 1 ∧ C.cf V t 0 (g / f) = C.cf V t m g / C.cf V t m f := by
  have ef := valuation_eq_of_coeff_ne_zero C ht hN hdiv hf hfc
  have eg := valuation_eq_of_coeff_ne_zero C ht hN hdiv hg hgc
  have hv0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have hf0 : f ≠ 0 := by
    rintro rfl; rw [map_zero] at ef; exact zpow_ne_zero _ hv0 ef.symm
  have hq : V.1.valuation (g / f) = 1 := by
    rw [map_div₀, ef, eg, div_self (zpow_ne_zero _ hv0)]
  refine ⟨hq, ?_⟩
  have hm := LeadingCoefficientMul₂.mul_lead C ht hE hL hN (f := g / f) (f' := f) (m := 0) (m' := m)
    (by rw [hq, neg_zero, zpow_zero]) hf
  rw [zero_add, div_mul_cancel₀ g hf0] at hm
  rw [hm, mul_div_assoc, div_self hfc, mul_one]

theorem valuation_sub_lt_one_of_constCoeff_eq (ht : B.IsUnif V t)
    (hL : ∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f')
    (hN : ∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔
      ∀ j, N < j → C.cf V t j f = 0))
    {G G' : C.F} (hG : V.1.valuation G ≤ 1) (hG' : V.1.valuation G' ≤ 1)
    (h0 : C.cf V t 0 G = C.cf V t 0 G') : V.1.valuation (G' - G) < 1 := by
  have hle : V.1.valuation (G' - G) ≤ V.1.valuation t ^ (-(-1 : ℤ)) := by
    refine (hN _ (-1)).2 fun j hj => ?_
    have e : G' - G = (-1 : Ω) • G + G' := by rw [neg_one_smul]; ring
    rw [e, hL, neg_one_mul]
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ j by omega) with rfl | hlt
    · rw [h0]; ring
    · rw [(hN G 0).1 (by rw [neg_zero, zpow_zero]; exact hG) j hlt,
        (hN G' 0).1 (by rw [neg_zero, zpow_zero]; exact hG') j hlt]; ring
  rw [neg_neg, zpow_one] at hle
  exact lt_of_le_of_lt hle ht.1

end L

end PadicSections.G.Mv
