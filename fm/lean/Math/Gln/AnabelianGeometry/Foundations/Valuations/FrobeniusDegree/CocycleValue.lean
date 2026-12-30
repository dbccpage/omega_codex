import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ApproximateRoot

namespace PadicSections
namespace G
namespace RatioValueConstantPower

open GeomSumConstantValues FrobeniusRatioValuation RootNearConstant

variable {E : Type} [Field E]

theorem val_main (p : ℕ) [Fact p.Prime] [CharP E p] [IsAlgClosed E] (W : ValuationSubring E)
    (y : E ≃+* E) (hy : ∀ a, y a ∈ W ↔ a ∈ W) (n : ℕ)
    (hyc : ∀ c : E, (∃ k, 1 ≤ k ∧ c ^ (p ^ k) = c) → y c = c ^ (p ^ n))
    (j : ℕ) (hj : 1 ≤ j) (M : ℕ) (hM : p ^ n - 1 = (p ^ j - 1) * M) (hn : 1 ≤ n)
    (c f w : E) (hc : ∃ k, 1 ≤ k ∧ c ^ (p ^ k) = c) (hc0 : c ≠ 0)
    (hfc : W.valuation (f - c) < 1) (hyf : y f = f) (hw : w ^ (p ^ j - 1) = f) :
    y w / w = c ^ M := by
  have hp := (Fact.out : p.Prime)
  have hpj : 2 ≤ p ^ j := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj)
  have hpn : 2 ≤ p ^ n := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn)
  obtain ⟨kc, hkc, hckc⟩ := hc
  have hcv : W.valuation c = 1 := val_const_one p W c hc0 kc hkc hckc
  have hfv : W.valuation f = 1 := by
    have : f = (f - c) + c := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hcv]; exact hfc), hcv]
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hw
    rw [← hw, map_zero] at hfv; exact zero_ne_one hfv
  have hwv : W.valuation w = 1 := by
    apply valuation_eq_one_of_pow_eq_one₂ W w (p ^ j - 1) (by omega)
    rw [← map_pow, hw, hfv]
  have hwW : w ∈ W := (W.valuation_le_one_iff _).1 hwv.le
  obtain ⟨g, hg, hwg⟩ := near_root p W c w ⟨kc, hkc, hckc⟩ hc0 j hj hwW (by rw [hw]; exact hfc)
  have h1 : W.valuation (y w - w ^ (p ^ n)) < 1 := by
    have he : y w - w ^ (p ^ n) = y (w - g) + (g - w) ^ (p ^ n) := by
      rw [map_sub, hyc g hg, sub_pow_char_pow]; ring
    rw [he]
    apply Valuation.map_add_lt
    · exact keep_lt_one W y hy _ hwg
    · rw [map_pow]
      have : W.valuation (g - w) < 1 := by rw [← neg_sub, Valuation.map_neg]; exact hwg
      exact pow_lt_one₀ zero_le' this (by omega)
  have hfW : f ∈ W := (W.valuation_le_one_iff _).1 hfv.le
  have hcW : c ∈ W := const_mem p W c ⟨kc, hkc, hckc⟩
  have h2 : W.valuation (y w / w - w ^ (p ^ n - 1)) < 1 := by
    have he : y w / w - w ^ (p ^ n - 1) = (y w - w ^ (p ^ n)) / w := by
      rw [sub_div, pow_sub₀ w hw0 (by omega : 1 ≤ p ^ n), pow_one]; ring
    rw [he, map_div₀, hwv, div_one]; exact h1
  have h3 : w ^ (p ^ n - 1) = f ^ M := by rw [hM, pow_mul, hw]
  have h4 : W.valuation (f ^ M - c ^ M) < 1 := by
    rw [← Commute.geom_sum₂_mul (Commute.all f c), map_mul]
    have hq : W.valuation (∑ i ∈ Finset.range M, f ^ i * c ^ (M - 1 - i)) ≤ 1 :=
      (W.valuation_le_one_iff _).2
        (W.toSubring.sum_mem fun i _ => W.toSubring.mul_mem (W.toSubring.pow_mem hfW i) (W.toSubring.pow_mem hcW _))
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hfc
  have hu : ∃ k, 1 ≤ k ∧ (y w / w) ^ (p ^ k) = y w / w := by
    refine ⟨j, hj, ?_⟩
    have h5 : (y w / w) ^ (p ^ j - 1) = 1 := by
      rw [div_pow, ← map_pow, hw, hyf, ← hw, div_self (pow_ne_zero _ hw0)]
    calc (y w / w) ^ (p ^ j) = (y w / w) ^ (p ^ j - 1) * (y w / w) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = y w / w := by rw [h5, one_mul]
  have hcM : ∃ k, 1 ≤ k ∧ (c ^ M) ^ (p ^ k) = c ^ M :=
    ⟨kc, hkc, by rw [← pow_mul, mul_comm, pow_mul, hckc]⟩
  apply const_eq p W _ _ hu hcM
  have he : y w / w - c ^ M = (y w / w - w ^ (p ^ n - 1)) + (f ^ M - c ^ M) := by rw [h3]; ring
  rw [he]; exact Valuation.map_add_lt _ h2 h4

end RatioValueConstantPower
end G
end PadicSections
