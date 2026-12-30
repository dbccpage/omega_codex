import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder

namespace PadicSections
namespace G

section Near
variable {M : Type} [Field M]

theorem valuation_eq_one_of_sub_one_lt₂ (W : ValuationSubring M) {a : M} (ha : W.valuation (a - 1) < 1) :
    W.valuation a = 1 := by
  have := Valuation.map_eq_of_sub_lt W.valuation (x := 1) (y := a) (by simpa using ha)
  simpa using this

theorem valuation_mul_sub_one_lt_one₂ (W : ValuationSubring M) {a b : M} (ha : W.valuation (a - 1) < 1)
    (hb : W.valuation (b - 1) < 1) : W.valuation (a * b - 1) < 1 := by
  have hva := valuation_eq_one_of_sub_one_lt₂ W ha
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  refine Valuation.map_add_lt _ ?_ ha
  rw [map_mul, hva, one_mul]; exact hb

theorem valuation_pow_sub_one_lt_one₂ (W : ValuationSubring M) {a : M} (ha : W.valuation (a - 1) < 1) (n : ℕ) :
    W.valuation (a ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact valuation_mul_sub_one_lt_one₂ W ih ha

theorem valuation_geom_sum_eq_one (W : ValuationSubring M) {w z : M} (hw : W.valuation (w - 1) < 1)
    (hz : W.valuation (z - 1) < 1) (l : ℕ) (hl : W.valuation (l : M) = 1) :
    W.valuation (∑ i ∈ Finset.range l, w ^ i * z ^ (l - 1 - i)) = 1 := by
  have hs : (∑ i ∈ Finset.range l, w ^ i * z ^ (l - 1 - i)) - (l : M) =
      ∑ i ∈ Finset.range l, (w ^ i * z ^ (l - 1 - i) - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [← hl]
  apply Valuation.map_eq_of_sub_lt
  rw [hs, hl]
  apply Valuation.map_sum_lt _ one_ne_zero
  intro i _
  exact valuation_mul_sub_one_lt_one₂ W (valuation_pow_sub_one_lt_one₂ W hw i) (valuation_pow_sub_one_lt_one₂ W hz _)

end Near

section Approx
variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem valuation_root_sub_le_of_pow_sub_le {V : ValuationSubring F} {W : ValuationSubring M}
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) {t : F} (ht : t ≠ 0) (l : ℕ)
    (hl : W.valuation (l : M) = 1) (u : F) (w : M) (hwu : w ^ l = algebraMap F M u)
    (hw : W.valuation (w - 1) < 1) (z : F) (hz : V.valuation (z - 1) < 1) (n : ℕ)
    (hzn : V.valuation (z ^ l - u) ≤ V.valuation t ^ n) :
    W.valuation (w - algebraMap F M z) ≤ W.valuation (algebraMap F M t) ^ n := by
  have hz' : W.valuation (algebraMap F M z - 1) < 1 := by
    have := (valuation_lt_one_iff_algebraMap hW (z - 1)).1 hz
    simpa using this
  have hS := valuation_geom_sum_eq_one W hw hz' l hl
  have hprod := geom_sum₂_mul w (algebraMap F M z) l
  have hle : W.valuation (algebraMap F M (z ^ l - u)) ≤
      W.valuation (algebraMap F M t) ^ (n : ℤ) :=
    valuation_algebraMap_le_zpow hW ht (n := (n : ℤ)) (by rw [zpow_natCast]; exact hzn)
  rw [zpow_natCast] at hle
  calc W.valuation (w - algebraMap F M z)
      = W.valuation (∑ i ∈ Finset.range l, w ^ i * (algebraMap F M z) ^ (l - 1 - i)) *
          W.valuation (w - algebraMap F M z) := by rw [hS, one_mul]
    _ = W.valuation (w ^ l - (algebraMap F M z) ^ l) := by rw [← map_mul, hprod]
    _ = W.valuation (algebraMap F M (z ^ l - u)) := by
        rw [hwu, Valuation.map_sub_swap, ← map_pow (algebraMap F M), ← map_sub (algebraMap F M)]
    _ ≤ _ := hle

end Approx

end G
end PadicSections
