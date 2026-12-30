import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.DegreeAndDescent
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.DivisorOfPower
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.NormFactor

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem mem_reduction_place_of_value_mem {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {x : B.HPlace κ F} {h : L} (h1 : algebraMap L F h ∈ x.1)
    (h2 : vl x (algebraMap L F h) ∈ w) : h ∈ (rp x).1 := by
  by_contra hn
  set y := rp x with hy
  have hh0 : h ≠ 0 := by rintro rfl; exact hn y.1.zero_mem
  have hinv : y.1.valuation h⁻¹ < 1 := by
    have : 1 < y.1.valuation h := by rw [← not_le, y.1.valuation_le_one_iff]; exact hn
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ this
  have hinvm : h⁻¹ ∈ y.1 := (y.1.valuation_le_one_iff _).1 hinv.le
  obtain ⟨hm, hrd⟩ := hR.2.2.1 h⁻¹
  have c7 := (hR.2.2.2.2.2.2 ⟨algebraMap L F h⁻¹, hm⟩ y (fun x' hx' => (hR.2.2.2.2.1 x' h⁻¹ (hx' ▸ hinvm)).1)).2 x rfl
  rw [hrd, vl_eq_of_isFunField_of_valuation_lt_one hL y h⁻¹ 0 (by simpa using hinv), map_zero, sub_zero] at c7
  have hx1 : algebraMap L F h⁻¹ ∈ x.1 := (hR.2.2.2.2.1 x h⁻¹ hinvm).1
  have hmul := PlaceValueFactorization.vl_mul_of_mem hF x _ _ h1 hx1
  rw [← map_mul, mul_inv_cancel₀ hh0, map_one, PlaceValueFactorization.placeValue_one₆] at hmul
  have hw := w.valuation.map_mul (vl x (algebraMap L F h)) (vl x (algebraMap L F h⁻¹))
  rw [← hmul, map_one] at hw
  have : w.valuation (vl x (algebraMap L F h)) * w.valuation (vl x (algebraMap L F h⁻¹)) < 1 :=
    (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 h2)).trans_lt c7
  rw [← hw] at this; exact lt_irrefl _ this

theorem valuation_map_lt_one_of_eq_comap {F : Type} [Field F] (φ : F →+* F) (x y : ValuationSubring F) (hy : y = x.comap φ) (z : F)
    (hz : y.valuation z < 1) : x.valuation (φ z) < 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have hzm : z ∈ y := (y.valuation_le_one_iff _).1 hz.le
  have hzi : z⁻¹ ∉ y := by
    intro hm
    have := (y.valuation_le_one_iff _).2 hm
    rw [map_inv₀] at this
    have hpos : 0 < y.valuation z := by rw [zero_lt_iff]; simpa using h0
    exact absurd hz (not_lt.2 ((inv_le_one₀ hpos).1 this))
  rw [hy] at hzm hzi
  have h1 : φ z ∈ x := hzm
  have h2 : (φ z)⁻¹ ∉ x := by rw [← map_inv₀]; exact hzi
  have hle := (x.valuation_le_one_iff _).2 h1
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso; apply h2; rw [← x.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem reduction_comm_frobenius {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ]
    [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L) (hF : B.IsFunField κ F)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) (φ : F →ₐ[κ] F) (cφ : L →ₐ[k] L)
    (hφ : ∀ f, φ (algebraMap L F f) = algebraMap L F (cφ f)) (fr : B.HPlace κ F → B.HPlace κ F)
    (hfr : ∀ x, (fr x).1 = x.1.comap (φ : F →+* F)) (cfr : B.HPlace k L → B.HPlace k L)
    (hcfr : ∀ y, (cfr y).1 = y.1.comap (cφ : L →+* L)) (x : B.HPlace κ F) : rp (fr x) = cfr (rp x) := by
  refine place_eq_of_le_of_isAlgClosed hL fun f hf => ?_
  obtain ⟨c1, c2⟩ := hR.2.2.2.2.1 (fr x) f hf
  rw [hcfr]
  show cφ f ∈ (rp x).1
  have hm : algebraMap L F (cφ f) ∈ x.1 := by
    rw [← hφ]; have := c1; rw [hfr] at this; exact this
  refine mem_reduction_place_of_value_mem hL hF hR hm ?_
  obtain ⟨a, ha⟩ := PlaceValueExistence.exists_valuation_sub_lt_one_of_deg_one (fr x) (place_deg_eq_one_of_isAlgClosed₃ hF _) (algebraMap L F f) c1
  have hva : vl (fr x) (algebraMap L F f) = a := vl_eq_of_isFunField_of_valuation_lt_one hF _ _ a ha
  have hx : x.1.valuation (algebraMap L F (cφ f) - algebraMap κ F a) < 1 := by
    have := valuation_map_lt_one_of_eq_comap (φ : F →+* F) x.1 (fr x).1 (hfr x) _ ha
    simpa [map_sub, hφ] using this
  rw [vl_eq_of_isFunField_of_valuation_lt_one hF _ _ a hx, ← hva]; exact c2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
