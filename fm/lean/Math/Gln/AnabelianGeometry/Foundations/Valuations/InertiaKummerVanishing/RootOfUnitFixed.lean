import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SamePlace.ConjugatePlace
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ApproximateRoot

noncomputable section

namespace PadicSections
namespace G
namespace RootNearConstantFixed

open HE

theorem mv_lt_one {E : Type} [Field E] (c : GK E) (W : ValuationSubring (Cl E)) (a : Cl E) :
    (PlaceStabilizerPowers.mv c W).valuation a < 1 ↔ W.valuation ((c⁻¹ : GK E) a) < 1 := by
  rw [FrobeniusRatioValuation.lt_one_iff, FrobeniusRatioValuation.lt_one_iff, PlaceStabilizerPowers.mem_mv, map_inv₀]
  constructor
  · rintro (h | h)
    · left; rw [h, map_zero]
    · right; exact h
  · rintro (h | h)
    · left; exact (map_eq_zero_iff _ (AlgEquiv.injective _)).1 h
    · right; exact h

theorem fix_root (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP (Cl E) p]
    (W : ValuationSubring (Cl E)) (y : GK E) (hy : ∀ a, y a ∈ W ↔ a ∈ W)
    (hyc : ∀ a ∈ kSet (K := E) p, y a = a) (H c1 w : Cl E) (hyH : y H = H)
    (hc1 : c1 ∈ kSet (K := E) p) (hc10 : c1 ≠ 0) (hH : W.valuation (H - c1) < 1) (a : ℕ)
    (ha : 1 ≤ a) (hw : w ^ (p ^ a - 1) = H) : w ≠ 0 ∧ y w = w := by
  have hp := (Fact.out : p.Prime)
  have hpa : 2 ≤ p ^ a := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha)
  obtain ⟨n1, hn1, hc1n⟩ := hc1
  have hv1 : W.valuation c1 = 1 := GeomSumConstantValues.val_const_one p W c1 hc10 n1 hn1 hc1n
  have hvH : W.valuation H = 1 := by
    have e : H = c1 + (H - c1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hv1]; exact hH), hv1]
  have hH0 : H ≠ 0 := by
    rintro rfl; rw [map_zero] at hvH; exact zero_ne_one hvH
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hw; exact hH0 hw.symm
  have hvw : W.valuation w = 1 :=
    FrobeniusRatioValuation.valuation_eq_one_of_pow_eq_one₂ W w (p ^ a - 1) (by omega) (by rw [← map_pow, hw, hvH])
  have hwW : w ∈ W := (W.valuation_le_one_iff w).1 (le_of_eq hvw)
  obtain ⟨g, hg, hwg⟩ := RootNearConstant.near_root p W c1 w ⟨n1, hn1, hc1n⟩ hc10 a ha hwW
    (by rw [hw]; exact hH)
  have hyg : y g = g := hyc g hg
  have hd : W.valuation (y w - w) < 1 := by
    have e : y w - w = y (w - g) - (w - g) := by rw [map_sub, hyg]; ring
    rw [e]
    have h1 : W.valuation (y (w - g)) < 1 := FrobeniusRatioValuation.keep_lt_one W y.toRingEquiv hy (w - g) hwg
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hwg)
  have hξQ : (y w / w) ^ (p ^ a - 1) = 1 := by
    rw [div_pow, ← map_pow, hw, hyH, div_self hH0]
  have hξk : ∃ n : ℕ, 1 ≤ n ∧ (y w / w) ^ (p ^ n) = y w / w := ⟨a, ha, by
    have e : (y w / w) ^ (p ^ a) = (y w / w) ^ (p ^ a - 1) * (y w / w) := by
      rw [← pow_succ]; congr 1; omega
    rw [e, hξQ, one_mul]⟩
  have hξ1 : W.valuation (y w / w - 1) < 1 := by
    have e : y w / w - 1 = (y w - w) / w := by rw [sub_div, div_self hw0]
    rw [e, map_div₀, hvw, div_one]; exact hd
  have h := GeomSumConstantValues.const_eq p W (y w / w) 1 hξk ⟨1, le_refl 1, by simp⟩ hξ1
  exact ⟨hw0, (div_eq_one_iff_eq hw0).1 h⟩

end RootNearConstantFixed
end G
end PadicSections

end
