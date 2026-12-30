import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

namespace PadicSections
namespace Z

open Polynomial

theorem norm_intCast_le_one_ultrametric {K : Type} [NormedField K] [IsUltrametricDist K] (z : ℤ) :
    ‖(z : K)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one K z

theorem norm_le_one_of_isIntegral_int₃ {K : Type} [NormedField K] [IsUltrametricDist K] (b : K)
    (hb : IsIntegral ℤ b) : ‖b‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, hm, hp⟩ := hb
  have hp' : aeval b p = 0 := hp
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at hp'
  set n := p.natDegree
  have hn : n ≠ 0 := by
    intro h0
    rw [h0, Finset.sum_range_zero, zero_add, pow_zero] at hp'
    exact one_ne_zero hp'
  have hb0 : (1 : ℝ) ≤ ‖b‖ := hlt.le
  have hs : ‖∑ i ∈ Finset.range n, p.coeff i • b ^ i‖ ≤ ‖b‖ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [zsmul_eq_mul, norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖(p.coeff i : K)‖ * ‖b‖ ^ i ≤ 1 * ‖b‖ ^ i :=
          mul_le_mul_of_nonneg_right (norm_intCast_le_one_ultrametric _) (by positivity)
      _ = ‖b‖ ^ i := one_mul _
      _ ≤ ‖b‖ ^ (n - 1) := pow_le_pow_right₀ hb0 hi'
  have he : b ^ n = -∑ i ∈ Finset.range n, p.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hp'
  have h1 : ‖b‖ ^ n ≤ ‖b‖ ^ (n - 1) := by
    rw [← norm_pow, he, norm_neg]; exact hs
  have h2 : ‖b‖ ^ (n - 1) < ‖b‖ ^ n := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem norm_aeval_le_of_dvd_coeff {K : Type} [NormedField K] [IsUltrametricDist K] (b : K)
    (hb : ‖b‖ ≤ 1) (d : ℕ) (D : ℤ[X]) (hD : ∀ k, (d : ℤ) ∣ D.coeff k) :
    ‖aeval b D‖ ≤ ‖(d : K)‖ := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
  obtain ⟨e, he⟩ := hD k
  rw [zsmul_eq_mul, norm_mul, norm_pow, he, Int.cast_mul, norm_mul, Int.cast_natCast]
  calc ‖(d : K)‖ * ‖(e : K)‖ * ‖b‖ ^ k ≤ ‖(d : K)‖ * 1 * 1 := by
        gcongr
        · exact norm_intCast_le_one_ultrametric _
        · exact pow_le_one₀ (norm_nonneg _) hb
    _ = ‖(d : K)‖ := by ring

end Z
end PadicSections
