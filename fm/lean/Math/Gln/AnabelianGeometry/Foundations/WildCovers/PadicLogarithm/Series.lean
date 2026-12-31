import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.CurveLevel
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLogarithm.TruncationBound

open Filter Topology Polynomial

namespace PadicSections
namespace Y

theorem summable_padicLog_series {q : ℕ} [Fact q.Prime] (x : ℂ_[q]) (hx : ‖x - 1‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * (x - 1) ^ (n + 1)) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖x - 1‖ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg _) hx).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_inv_natCast_padicComplex_le (n + 1) (Nat.succ_pos n)) (by positivity)

theorem padicLogConvergesAdditive_holds : PadicLogConvergesAdditive := by
  intro q _
  let Lg : ℂ_[q] → ℂ_[q] := fun x => if ‖x - 1‖ < 1 then
    ∑' n : ℕ, (-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * (x - 1) ^ (n + 1) else 0
  have hL : IsPadicLogOnPrincipalUnits Lg := by
    intro x hx
    simp only [Lg, if_pos hx]
    exact (summable_padicLog_series x hx).hasSum
  refine ⟨Lg, hL, fun a b ha hb => ?_⟩
  set u := a - 1
  set v := b - 1
  set r := max ‖u‖ ‖v‖ with hr
  have hr1 : r < 1 := max_lt ha hb
  have hr0 : 0 ≤ r := (norm_nonneg u).trans (le_max_left _ _)
  have hab : a * b - 1 = u + v + u * v := by simp only [u, v]; ring
  have hab1 : ‖a * b - 1‖ < 1 := by
    rw [hab]
    refine lt_of_le_of_lt ?_ hr1
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_left _ _) (le_max_right _ _))
    · rw [norm_mul]
      calc ‖u‖ * ‖v‖ ≤ ‖u‖ * 1 := by gcongr
        _ = ‖u‖ := mul_one _
        _ ≤ r := le_max_left _ _
  have hT : ∀ x : ℂ_[q], ‖x - 1‖ < 1 → Tendsto (fun N => (PadicComplexTruncatedLogPolynomial N).eval (x - 1)) atTop (𝓝 (Lg x)) := by
    intro x hx
    have := (hL x hx).tendsto_sum_nat
    simpa only [← padicComplexTruncatedLogPolynomial_eval] using this
  have h1 := ((hT _ hab1).sub (hT _ ha)).sub (hT _ hb)
  have h2 : Tendsto (fun N => (PadicComplexTruncatedLogPolynomial N).eval (a * b - 1) - (PadicComplexTruncatedLogPolynomial N).eval u - (PadicComplexTruncatedLogPolynomial N).eval v)
      atTop (𝓝 0) := by
    have hb0 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) atTop (𝓝 0) := by
      have := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).mul_const r
      simpa [pow_succ, mul_assoc] using this
    refine squeeze_zero_norm (fun N => ?_) hb0
    rw [hab, ← truncatedLogAdditivityDefect_eval]
    exact truncatedLogAdditivityDefect_bound N hr0 hr1.le (le_max_left _ _) (le_max_right _ _) hb
  have := tendsto_nhds_unique h1 h2
  exact (sub_eq_zero.1 (by rw [← this]; ring))

end Y
end PadicSections
