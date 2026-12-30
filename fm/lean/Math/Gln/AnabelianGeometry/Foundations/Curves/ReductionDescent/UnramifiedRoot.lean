import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.ValuationSubringExtension
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.OrderDivisible

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem ne_zero_of_valuation_maximal_of_ne_top {F' : Type} [Field F'] (B : ValuationSubring F') (hB : B ≠ ⊤)
    (t : F') (ht : ∀ a : F', B.valuation a < 1 → B.valuation a ≤ B.valuation t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ : ∃ a : F', a ∉ B := by
    by_contra hc
    push Not at hc
    exact hB (top_unique fun x _ => hc x)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ B.zero_mem)
  have h1 : 1 < B.valuation a := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact ha
  have h2 : B.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht a⁻¹ h2
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at h3
  exact inv_ne_zero ha0 h3

theorem valuation_algebraMap_eq_zpow_of_over {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (V : ValuationSubring F) (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V)
    (f t : F) (ht0 : t ≠ 0) (m : ℤ) (h : V.valuation f = V.valuation t ^ m) :
    W.valuation (algebraMap F F' f) = W.valuation (algebraMap F F' t) ^ m := by
  set u := f * t ^ (-m) with hu
  have hVt : V.valuation t ≠ 0 := (map_ne_zero _).2 ht0
  have hu1 : V.valuation u = 1 := by
    rw [hu, map_mul, map_zpow₀, h, ← zpow_add₀ hVt, add_neg_cancel, zpow_zero]
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, map_zero] at hu1; exact zero_ne_one hu1
  have hmem : u ∈ V := (ValuationSubring.valuation_le_one_iff _ _).1 hu1.le
  have hmem' : u⁻¹ ∈ V := (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hu1, inv_one])
  have hW1 : algebraMap F F' u ∈ W := by rw [← hW] at hmem; exact hmem
  have hW2 : (algebraMap F F' u)⁻¹ ∈ W := by rw [← hW] at hmem'; rw [← map_inv₀]; exact hmem'
  have hWu : W.valuation (algebraMap F F' u) = 1 := by
    apply le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hW1)
    have := (ValuationSubring.valuation_le_one_iff _ _).2 hW2
    rw [map_inv₀] at this
    have hne : W.valuation (algebraMap F F' u) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hu0
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 this
  have hf : f = u * t ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  rw [hf, map_mul, map_zpow₀, map_mul, hWu, one_mul, map_zpow₀]

theorem isDivisorDivisibleOff_of_unramified_root {E F F' : Type} [Field E] [IsAlgClosed E] [Field F] [Field F']
    [Algebra E F] [Algebra E F'] [Algebra F F'] [IsScalarTower E F F'] (hF : IsFunField E F)
    (S : Set (HPlace E F)) (hU : IsUnramifiedOffPlaces S F') (l : ℕ) (hl : 0 < l) (f : F) (hf : f ≠ 0)
    (y : F') (hy : y ^ l = algebraMap F F' f) : IsDivisorDivisibleOff S l f := by
  obtain ⟨-, hunif, hdiv, -⟩ := CBaseT_base E F hF
  obtain ⟨D, hD⟩ := hdiv f hf
  refine ⟨hf, D, hD, fun P hP => ?_⟩
  obtain ⟨t, ht⟩ := hunif P
  obtain ⟨B, hB⟩ := PadicSections.H.exists_valuationSubring_comap_eq₁₅ (algebraMap F F') P.1
  have hBtop : B ≠ ⊤ := by
    rintro rfl
    apply P.2.2
    rw [← hB]
    exact top_unique fun x _ => by simp [ValuationSubring.mem_comap]
  let W : HPlace E F' := ⟨B, fun c => by
    rw [IsScalarTower.algebraMap_apply E F F']
    have : algebraMap E F c ∈ B.comap (algebraMap F F') := hB ▸ P.2.1 c
    exact this, hBtop⟩
  have htW : IsUnif W (algebraMap F F' t) := hU W P hP hB.symm t ht
  have ht0 : t ≠ 0 := ne_zero_of_valuation_maximal_of_ne_top P.1 P.2.2 t ht.2
  have h1 := valuation_algebraMap_eq_zpow_of_over P.1 B hB f t ht0 (D P) (hD P t ht)
  rw [← hy, map_pow] at h1
  exact dvd_of_valuation_pow_eq_uniformizer_zpow₂ B (algebraMap F F' t) y htW.1 htW.2
    ((map_ne_zero _).2 ht0) l hl (D P) h1

end G
end PadicSections
