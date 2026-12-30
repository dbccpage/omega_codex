import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem place_valuation_algebraMap_eq_one₉ (V : B.HPlace k Y) (c : k) (hc : c ≠ 0) :
    V.1.valuation (algebraMap k Y c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have hm : V.1.valuation (algebraMap k Y c) * V.1.valuation (algebraMap k Y c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have hlt : V.1.valuation (algebraMap k Y c) < 1 := lt_of_le_of_ne h1 hne
  have : V.1.valuation (algebraMap k Y c) * V.1.valuation (algebraMap k Y c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [hm] at this
  exact lt_irrefl _ this

theorem place_valuation_aeval_eq_pow_natDegree (V : B.HPlace k Y) (z : Y) (hz : 1 < V.1.valuation z) (g : k[X])
    (hg : g ≠ 0) : V.1.valuation (aeval z g) = V.1.valuation z ^ g.natDegree := by
  rw [aeval_eq_sum_range]
  rw [Valuation.map_sum_eq_of_lt (j := g.natDegree) _ (Finset.self_mem_range_succ _)]
  · rw [Algebra.smul_def, map_mul, map_pow, place_valuation_algebraMap_eq_one₉ V _ (by simpa using hg), one_mul]
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    have hil : i < g.natDegree := by omega
    have e2 : V.1.valuation (g.coeff g.natDegree • z ^ g.natDegree) =
        V.1.valuation z ^ g.natDegree := by
      rw [Algebra.smul_def, map_mul, map_pow, place_valuation_algebraMap_eq_one₉ V _ (by simpa using hg), one_mul]
    have e1 : V.1.valuation (g.coeff i • z ^ i) =
        V.1.valuation (algebraMap k Y (g.coeff i)) * V.1.valuation z ^ i := by
      rw [Algebra.smul_def, map_mul, map_pow]
    rw [e1, e2]
    calc V.1.valuation (algebraMap k Y (g.coeff i)) * V.1.valuation z ^ i
        ≤ V.1.valuation z ^ i :=
          mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 _))
      _ < V.1.valuation z ^ g.natDegree := pow_lt_pow_right₀ hz hil

theorem artinSchreier_valuation_at_infinity (p : ℕ) (hp : 2 ≤ p) (f : k[X]) (hf : 0 < f.natDegree)
    (z y : Y) (hrel : y ^ p - y = aeval z f) (V : B.HPlace k Y) (hzV : z ∉ V.1) :
    1 < V.1.valuation z ∧ 1 < V.1.valuation y ∧
      V.1.valuation y ^ p = V.1.valuation z ^ f.natDegree := by
  have hz : 1 < V.1.valuation z := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hzV
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hfz := place_valuation_aeval_eq_pow_natDegree V z hz f hf0
  have hzd : 1 < V.1.valuation z ^ f.natDegree := one_lt_pow₀ hz (by omega)
  have hy : 1 < V.1.valuation y := by
    by_contra hle
    rw [not_lt] at hle
    have : V.1.valuation (y ^ p - y) ≤ 1 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hle)
      rw [map_pow]; exact pow_le_one' hle p
    rw [hrel, hfz] at this
    exact absurd this (not_le.mpr hzd)
  refine ⟨hz, hy, ?_⟩
  have hlt : V.1.valuation y < V.1.valuation (y ^ p) := by
    rw [map_pow]
    calc V.1.valuation y = V.1.valuation y ^ 1 := (pow_one _).symm
      _ < V.1.valuation y ^ p := pow_lt_pow_right₀ hy (by omega)
  have := Valuation.map_sub_eq_of_lt_left V.1.valuation hlt
  rw [hrel, hfz, map_pow] at this
  exact this.symm

end

end G
end PadicSections
