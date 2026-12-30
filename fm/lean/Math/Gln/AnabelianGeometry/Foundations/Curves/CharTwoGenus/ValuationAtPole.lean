import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Lemmas

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem valuation_sq_eq_pow_twentyOne_at_pole {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (V : HPlace K Y) (hzV : z ∉ V.1) :
    1 < V.1.valuation z ∧ V.1.valuation y ^ 2 = V.1.valuation z ^ 21 := by
  have hz1 : 1 < V.1.valuation z := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hzV
  have hz0 : z ≠ 0 := by rintro rfl; exact hzV V.1.zero_mem
  have ha1 : V.1.valuation (algebraMap K Y a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have hw : V.1.valuation (algebraMap K Y a / z) < 1 := by
    by_contra h
    push Not at h
    have e : V.1.valuation (algebraMap K Y a / z) * V.1.valuation z =
        V.1.valuation (algebraMap K Y a) := by
      rw [← map_mul, div_mul_cancel₀ _ hz0]
    have : 1 * V.1.valuation z ≤ V.1.valuation (algebraMap K Y a / z) * V.1.valuation z :=
      by gcongr
    rw [one_mul, e] at this
    exact absurd (lt_of_lt_of_le hz1 this) (not_lt.2 ha1)
  have hw21 : V.1.valuation ((algebraMap K Y a / z) ^ 21) < V.1.valuation (z ^ 21) := by
    rw [map_pow, map_pow]
    calc V.1.valuation (algebraMap K Y a / z) ^ 21 < 1 := pow_lt_one₀ zero_le hw (by norm_num)
      _ < V.1.valuation z ^ 21 := one_lt_pow₀ hz1 (by norm_num)
  have hc : V.1.valuation (z ^ 21 + (algebraMap K Y a / z) ^ 21) = V.1.valuation z ^ 21 := by
    rw [Valuation.map_add_eq_of_lt_left _ hw21, map_pow]
  have hc1 : 1 < V.1.valuation (y ^ 2 + y) := by
    rw [hy, hc]; exact one_lt_pow₀ hz1 (by norm_num)
  have hyV : y ∉ V.1 := by
    intro hyV
    have : y ^ 2 + y ∈ V.1 := V.1.add_mem _ _ (V.1.pow_mem hyV 2) hyV
    rw [← V.1.valuation_le_one_iff] at this
    exact absurd hc1 (not_lt.2 this)
  have hy1 : 1 < V.1.valuation y := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hyV
  have hlt : V.1.valuation y < V.1.valuation (y ^ 2) := by
    rw [map_pow]
    calc V.1.valuation y = V.1.valuation y ^ 1 := (pow_one _).symm
      _ < V.1.valuation y ^ 2 := pow_lt_pow_right₀ hy1 (by norm_num)
  refine ⟨hz1, ?_⟩
  rw [← map_pow, ← Valuation.map_add_eq_of_lt_left _ hlt, hy, hc]

end G
end PadicSections
