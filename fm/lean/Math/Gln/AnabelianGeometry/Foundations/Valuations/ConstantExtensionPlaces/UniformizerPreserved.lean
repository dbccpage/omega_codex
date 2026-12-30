import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.UniformizerLemmas

noncomputable section

namespace PadicSections
namespace G

open B

section

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  (V : HPlace ka K) (W : ValuationSubring (ConstantFieldCompositum₃ ka K))
  (hW : W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)

include hW in
theorem exists_valuation_eq_unif_pow {t : K} (ht : IsUnif V t) {D : ℕ}
    (hD : ∀ a : K, a ∈ V.1 → V.1.valuation (a ^ (Nat.card ka ^ D) - a) < 1) (hD1 : 1 ≤ D)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ, ∀ z : ConstantFieldCompositum₃ ka K, (z : AlgebraicClosure K) ∈ ValuationRingAdjoinRoots ka K V.1 n →
      W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t) ^ m ≤ W.valuation z →
      ∃ k : ℕ, W.valuation z = W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t) ^ k := by
  intro m
  induction m with
  | zero =>
    intro z hz hle
    refine ⟨0, ?_⟩
    rw [pow_zero] at hle ⊢
    exact le_antisymm ((W.valuation_le_one_iff _).2 (valuationRingAdjoinRoots_mem V W hW hn _ hz)) hle
  | succ m ih =>
    intro z hz hle
    have hzW : z ∈ W := valuationRingAdjoinRoots_mem V W hW hn _ hz
    by_cases h1 : W.valuation z = 1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    have hlt : W.valuation z < 1 := lt_of_le_of_ne ((W.valuation_le_one_iff _).2 hzW) h1
    set a := W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t) with ha
    have hv0 := Voc_unif_ne_zero V ht
    have ht0 : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    have ha0 : a ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ht0)
    have hz0 : W.valuation z ≠ 0 := by
      intro h; rw [h] at hle; exact pow_ne_zero _ ha0 (le_antisymm hle zero_le')
    obtain ⟨w, hw, e⟩ := constExt_frobenius_sub_eq_unif_mul V ht hD hn z hz
    have hE : 2 ≤ Nat.card ka ^ (n * D) := by
      have : 1 < Nat.card ka ^ (n * D) :=
        Nat.one_lt_pow (Nat.mul_pos hn hD1).ne' Finite.one_lt_card
      omega
    have hpow : W.valuation z ^ (Nat.card ka ^ (n * D)) < W.valuation z := by
      have h4 : W.valuation z ^ (Nat.card ka ^ (n * D)) ≤ W.valuation z ^ 2 :=
        pow_le_pow_right_of_le_one' hlt.le hE
      have h3 : W.valuation z * W.valuation z < 1 * W.valuation z :=
        mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hz0)
      rw [one_mul, ← pow_two] at h3
      exact h4.trans_lt h3
    have hvz : W.valuation (z ^ (Nat.card ka ^ (n * D)) - z) = W.valuation z := by
      apply Valuation.map_sub_eq_of_lt_right; rw [map_pow]; exact hpow
    rw [e, map_mul] at hvz
    have hw2 : a ^ m ≤ W.valuation w := by
      apply le_of_mul_le_mul_right_of_ne_zero ha0
      rw [← pow_succ, mul_comm (W.valuation w), hvz]; exact hle
    obtain ⟨k, hk⟩ := ih w hw hw2
    exact ⟨k + 1, by rw [← hvz, hk, pow_succ']⟩

end

theorem constExtUniformizer_holds : ConstExtUniformizer := by
  intro ka K _ _ _ _ hK V W hW t ht
  have hlt : W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t) < 1 :=
    (valuation_algebraMap_lt_one_iff_of_comap_eq₄ V.1 W hW t).2 ht.1
  refine ⟨hlt, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; exact zero_le'
  obtain ⟨D, hD1, hD⟩ := exists_valuation_frobenius_sub_lt_one₂ ka K hK V
  obtain ⟨n, hn, M, hM⟩ := exists_unif_pow_mul_mem_adjoinRoots hK V ht (x : AlgebraicClosure K) x.2
  set a := W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t) with ha
  have hv0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have htL : algebraMap K (ConstantFieldCompositum₃ ka K) t ≠ 0 := (_root_.map_ne_zero _).2 ht0
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff _).2 htL
  set z : ConstantFieldCompositum₃ ka K := algebraMap K (ConstantFieldCompositum₃ ka K) t ^ M * x with hz
  have hzR : (z : AlgebraicClosure K) ∈ ValuationRingAdjoinRoots ka K V.1 n := by
    simpa [hz] using hM
  have hz0 : z ≠ 0 := mul_ne_zero (pow_ne_zero _ htL) hx0
  have hzW : z ∈ W := valuationRingAdjoinRoots_mem V W hW hn _ hzR
  obtain ⟨m, hm⟩ := exists_valuation_unif_pow_le V W hW hK ht z hz0 hzW
  obtain ⟨k, hk⟩ := exists_valuation_eq_unif_pow V W hW ht hD hD1 hn m z hzR hm
  rw [hz, map_mul, map_pow] at hk
  by_cases hkM : k ≤ M
  · exfalso
    have h1 : a ^ M ≤ a ^ k := pow_le_pow_right_of_le_one' hlt.le hkM
    have h2 : 1 * a ^ M ≤ W.valuation x * a ^ M := by
      rw [one_mul, mul_comm (W.valuation x), hk]; exact h1
    exact absurd hx (not_lt.2 (le_of_mul_le_mul_right_of_ne_zero (pow_ne_zero _ ha0) h2))
  · have h1 : a ^ k ≤ a ^ (M + 1) := pow_le_pow_right_of_le_one' hlt.le (by omega)
    have h2 : W.valuation x * a ^ M ≤ a * a ^ M := by
      rw [mul_comm (W.valuation x), hk, ← pow_succ']; exact h1
    exact le_of_mul_le_mul_right_of_ne_zero (pow_ne_zero _ ha0) h2

end G
end PadicSections

end
