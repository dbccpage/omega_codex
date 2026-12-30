import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Monomials
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties
namespace LeadingCoefficientMul₂

open PadicSections.B ExpansionUnderAutomorphism ExpansionCoefficientLinear

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {V : C.CurvePlace₂} {t : C.F}

theorem mul_lead (ht : IsUnif V t) (hE : ∀ f : C.F, ∃! a : ℤ → Ω, C.IsExp V t f a)
    (hL : ∀ (j : ℤ) (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f')
    (hN : ∀ (f : C.F) (N : ℤ), (V.1.valuation f ≤ V.1.valuation t ^ (-N) ↔
      ∀ j, N < j → C.cf V t j f = 0))
    {f f' : C.F} {m m' : ℤ} (hf : V.1.valuation f ≤ V.1.valuation t ^ (-m))
    (hf' : V.1.valuation f' ≤ V.1.valuation t ^ (-m')) :
    C.cf V t (m + m') (f * f') = C.cf V t m f * C.cf V t m' f' := by
  have hv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 hv0
  have h1 : V.1.valuation t ≤ 1 := ht.1.le
  have htne : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hc1 : ∀ c : Ω, V.1.valuation (algebraMap Ω C.F c) ≤ 1 :=
    fun c => (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  set a := C.cf V t m f
  set b := C.cf V t m' f'
  have hgen : ∀ (h : C.F) (n : ℤ), V.1.valuation h ≤ V.1.valuation t ^ (-n) →
      V.1.valuation (h - algebraMap Ω C.F (C.cf V t n h) * t ^ (-n)) ≤
        V.1.valuation t ^ (-(n - 1)) := by
    intro h n hh
    refine (hN _ (n - 1)).2 fun j hj => ?_
    rw [laurentCoeff_sub₄ C hL, laurentCoeff_algebraMap_mul C hL hN]
    rcases eq_or_lt_of_le (show n ≤ j by omega) with rfl | hlt
    · rw [mono C ht hE]; ring
    · rw [(hN h n).1 hh j hlt, (hN (t ^ (-n)) n).1 (by rw [map_zpow₀]) j hlt]; ring
  set g := f - algebraMap Ω C.F a * t ^ (-m) with hgdef
  set g' := f' - algebraMap Ω C.F b * t ^ (-m') with hg'def
  have hg : V.1.valuation g ≤ V.1.valuation t ^ (-(m - 1)) := hgen f m hf
  have hg' : V.1.valuation g' ≤ V.1.valuation t ^ (-(m' - 1)) := hgen f' m' hf'
  have hdec : f * f' = algebraMap Ω C.F (a * b) * t ^ (-(m + m')) +
      (algebraMap Ω C.F a * t ^ (-m) * g' + algebraMap Ω C.F b * t ^ (-m') * g + g * g') := by
    have : t ^ (-(m + m')) = t ^ (-m) * t ^ (-m') := by rw [neg_add, zpow_add₀ htne]
    rw [this, map_mul, hgdef, hg'def]; ring
  have hexp : ∀ x y : ℤ, V.1.valuation t ^ x * V.1.valuation t ^ y =
      V.1.valuation t ^ (x + y) := fun x y => (zpow_add₀ hv0 x y).symm
  have hT1 : V.1.valuation (algebraMap Ω C.F a * t ^ (-m) * g') ≤
      V.1.valuation t ^ (-(m + m' - 1)) := by
    rw [map_mul, map_mul, map_zpow₀]
    calc _ ≤ 1 * V.1.valuation t ^ (-m) * V.1.valuation t ^ (-(m' - 1)) :=
          mul_le_mul' (mul_le_mul' (hc1 a) le_rfl) hg'
      _ = V.1.valuation t ^ (-(m + m' - 1)) := by
          rw [one_mul, hexp]; congr 1; ring
  have hT2 : V.1.valuation (algebraMap Ω C.F b * t ^ (-m') * g) ≤
      V.1.valuation t ^ (-(m + m' - 1)) := by
    rw [map_mul, map_mul, map_zpow₀]
    calc _ ≤ 1 * V.1.valuation t ^ (-m') * V.1.valuation t ^ (-(m - 1)) :=
          mul_le_mul' (mul_le_mul' (hc1 b) le_rfl) hg
      _ = V.1.valuation t ^ (-(m + m' - 1)) := by
          rw [one_mul, hexp]; congr 1; ring
  have hT3 : V.1.valuation (g * g') ≤ V.1.valuation t ^ (-(m + m' - 1)) := by
    rw [map_mul]
    calc _ ≤ V.1.valuation t ^ (-(m - 1)) * V.1.valuation t ^ (-(m' - 1)) := mul_le_mul' hg hg'
      _ = V.1.valuation t ^ (-(m + m' - 1) + 1) := by rw [hexp]; congr 1; ring
      _ ≤ _ := zpow_le_zpow_right_of_le_one₀ h0 h1 (by omega)
  have hr : V.1.valuation (algebraMap Ω C.F a * t ^ (-m) * g' + algebraMap Ω C.F b * t ^ (-m') * g +
      g * g') ≤ V.1.valuation t ^ (-(m + m' - 1)) :=
    (V.1.valuation.map_add _ _).trans (max_le ((V.1.valuation.map_add _ _).trans
      (max_le hT1 hT2)) hT3)
  rw [hdec, laurentCoeff_add₅ C hL, laurentCoeff_algebraMap_mul C hL hN, mono C ht hE, (hN _ _).1 hr (m + m') (by omega)]
  ring

end LeadingCoefficientMul₂
end PadicSections.G.ThetaVarieties
