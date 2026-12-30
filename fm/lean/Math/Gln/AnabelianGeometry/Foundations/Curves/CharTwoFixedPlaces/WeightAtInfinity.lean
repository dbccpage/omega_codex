import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityValuation

noncomputable section

namespace PadicSections
namespace G
namespace KloostermanPoleValuation

open Polynomial

open Classical in
def DD (N : ℕ) {k : Type} [Field k] (A B : k[X]) : ℕ :=
  max (if A = 0 then 0 else 2 * A.natDegree) (if B = 0 then 0 else 2 * B.natDegree + N)

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem valuation_at_infinity_of_artinSchreier (N : ℕ) (hN : N ≠ 0) (c : k) (z y : Y)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) (V : B.HPlace k Y) (hzV : z ∉ V.1) :
    1 < V.1.valuation z ∧ 1 < V.1.valuation y ∧ V.1.valuation y ^ 2 = V.1.valuation z ^ N := by
  have hz : 1 < V.1.valuation z := by rw [← not_le, V.1.valuation_le_one_iff]; exact hzV
  have hcz : V.1.valuation (algebraMap k Y c / z) < 1 := by
    by_cases hc : c = 0
    · simp [hc]
    · rw [map_div₀, place_valuation_algebraMap_eq_one₉ V c hc, one_div]
      exact inv_lt_one_of_one_lt₀ hz
  have hg : V.1.valuation (z ^ N + (algebraMap k Y c / z) ^ N) = V.1.valuation z ^ N := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow]
    rw [map_pow, map_pow]
    exact lt_of_le_of_lt (pow_le_one₀ zero_le hcz.le) (one_lt_pow₀ hz hN)
  have hy : 1 < V.1.valuation y := by
    by_contra hy
    rw [not_lt] at hy
    have h1 : V.1.valuation (y ^ 2 + y) ≤ 1 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hy)
      rw [map_pow]; exact pow_le_one₀ zero_le hy
    rw [hrel, hg] at h1
    exact absurd (lt_of_lt_of_le (one_lt_pow₀ hz hN) h1) (lt_irrefl _)
  refine ⟨hz, hy, ?_⟩
  have hlt : V.1.valuation y < V.1.valuation (y ^ 2) := by
    rw [map_pow]
    calc V.1.valuation y = V.1.valuation y ^ 1 := (pow_one _).symm
      _ < V.1.valuation y ^ 2 := pow_lt_pow_right₀ hy (by norm_num)
  have := Valuation.map_add_eq_of_lt_left _ hlt
  rw [hrel, hg, map_pow] at this
  exact this.symm

theorem vAB (N : ℕ) (hN : Odd N) (c : k) (z y : Y)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) (V : B.HPlace k Y) (hzV : z ∉ V.1)
    (A B : k[X]) (hAB : ¬ (A = 0 ∧ B = 0)) :
    V.1.valuation (aeval z A + aeval z B * y) ^ 2 = V.1.valuation z ^ DD N A B := by
  obtain ⟨hz, -, hyz⟩ := valuation_at_infinity_of_artinSchreier N (by obtain ⟨r, hr⟩ := hN; omega) c z y hrel V hzV
  have hA : A ≠ 0 → V.1.valuation (aeval z A) ^ 2 = V.1.valuation z ^ (2 * A.natDegree) := by
    intro h; rw [place_valuation_aeval_eq_pow_natDegree V z hz A h, ← pow_mul, Nat.mul_comm]
  have hB : B ≠ 0 → V.1.valuation (aeval z B * y) ^ 2 =
      V.1.valuation z ^ (2 * B.natDegree + N) := by
    intro h
    rw [map_mul, mul_pow, place_valuation_aeval_eq_pow_natDegree V z hz B h, hyz, ← pow_mul, ← pow_add, Nat.mul_comm]
  by_cases hA0 : A = 0
  · have hB0 : B ≠ 0 := fun h => hAB ⟨hA0, h⟩
    rw [hA0, map_zero, zero_add, hB hB0]
    simp [DD, hB0]
  by_cases hB0 : B = 0
  · rw [hB0, map_zero, zero_mul, add_zero, hA hA0]
    simp [DD, hA0]
  have hne : 2 * A.natDegree ≠ 2 * B.natDegree + N := by
    intro h; obtain ⟨r, hr⟩ := hN; omega
  have hDD : DD N A B = max (2 * A.natDegree) (2 * B.natDegree + N) := by simp [DD, hA0, hB0]
  rw [hDD]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : V.1.valuation (aeval z A) < V.1.valuation (aeval z B * y) := by
      by_contra hc
      rw [not_lt] at hc
      have := pow_le_pow_left₀ zero_le hc 2
      rw [hA hA0, hB hB0] at this
      exact absurd ((pow_le_pow_iff_right₀ hz).1 this) (not_le.2 hlt)
    rw [Valuation.map_add_eq_of_lt_right _ h1, hB hB0, max_eq_right hlt.le]
  · have h1 : V.1.valuation (aeval z B * y) < V.1.valuation (aeval z A) := by
      by_contra hc
      rw [not_lt] at hc
      have := pow_le_pow_left₀ zero_le hc 2
      rw [hA hA0, hB hB0] at this
      exact absurd ((pow_le_pow_iff_right₀ hz).1 this) (not_le.2 hlt)
    rw [Valuation.map_add_eq_of_lt_left _ h1, hA hA0, max_eq_left hlt.le]

theorem indep (N : ℕ) (hN : Odd N) (c : k) (z y : Y)
    (hrel : y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N) (V : B.HPlace k Y) (hzV : z ∉ V.1)
    (A B : k[X]) (h0 : aeval z A + aeval z B * y = 0) : A = 0 ∧ B = 0 := by
  by_contra hAB
  obtain ⟨hz, -, -⟩ := valuation_at_infinity_of_artinSchreier N (by obtain ⟨r, hr⟩ := hN; omega) c z y hrel V hzV
  have := vAB N hN c z y hrel V hzV A B hAB
  rw [h0, map_zero, zero_pow two_ne_zero] at this
  exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)) this.symm

end

end KloostermanPoleValuation
end G
end PadicSections
