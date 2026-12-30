import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.CoefficientBounds
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ} {z : Fin g → ℂ_[p]}

theorem multiIndexTotalDegree_eq_sum (I : Fin g →₀ ℕ) : multiIndexTotalDegree I = ∑ i, I i := by
  unfold multiIndexTotalDegree
  exact Finsupp.sum_fintype _ _ fun _ => rfl

theorem norm_taylorCoeffAt_term_le (hr : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) (f : MvPowerSeries (Fin g) ℂ_[p])
    (I J : Fin g →₀ ℕ) :
    ‖coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i)‖ * r ^ multiIndexTotalDegree I ≤
      ‖coeff J f‖ * r ^ multiIndexTotalDegree J := by
  by_cases h : ∀ i, I i ≤ J i
  · have hprod : ‖∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i)‖ ≤
        ∏ i, r ^ (J i - I i) := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      rw [norm_mul, norm_pow]
      calc ‖(((J i).choose (I i) : ℕ) : ℂ_[p])‖ * ‖z i‖ ^ (J i - I i) ≤ 1 * r ^ (J i - I i) := by
            gcongr
            · exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
            · exact hz i
        _ = r ^ (J i - I i) := one_mul _
    have hdeg : r ^ multiIndexTotalDegree J = (∏ i, r ^ (J i - I i)) * r ^ multiIndexTotalDegree I := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, multiIndexTotalDegree_eq_sum, multiIndexTotalDegree_eq_sum,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h i
      omega
    rw [hdeg, norm_mul, mul_assoc]
    gcongr
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h0 : ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi]; simp)
    rw [h0, mul_zero, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)

theorem summable_taylorCoeffAt_terms (hr : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    Summable fun J : Fin g →₀ ℕ =>
      coeff J f * ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  have hpos : 0 < r ^ multiIndexTotalDegree I := pow_pos hr _
  have ht := (tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hf).div_const (r ^ multiIndexTotalDegree I)
  rw [zero_div] at ht
  refine squeeze_zero_norm (fun J => ?_) ht
  rw [le_div_iff₀ hpos]
  exact norm_taylorCoeffAt_term_le hr hz f I J

theorem norm_taylorCoeffAt_le (hr0 : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    ‖taylorCoeffAt z f I‖ ≤ polyradiusGaussNorm (fun _ => r) f / r ^ multiIndexTotalDegree I := by
  have hpos : 0 < r ^ multiIndexTotalDegree I := pow_pos hr0 _
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun J => ?_
  rw [le_div_iff₀ hpos]
  exact (norm_taylorCoeffAt_term_le hr0 hz f I J).trans (norm_coeff_mul_pow_le_polyradiusGaussNorm₂ hf J)

theorem taylorCoeffAt_add (hr : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (f + f') I = taylorCoeffAt z f I + taylorCoeffAt z f' I := by
  unfold taylorCoeffAt
  rw [← (summable_taylorCoeffAt_terms hr hz hf I).tsum_add (summable_taylorCoeffAt_terms hr hz hf' I)]
  congr 1
  funext J
  rw [map_add, add_mul]

theorem taylorCoeffAt_sub (hr : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) {f f' : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (f - f') I = taylorCoeffAt z f I - taylorCoeffAt z f' I := by
  unfold taylorCoeffAt
  rw [← (summable_taylorCoeffAt_terms hr hz hf I).tsum_sub (summable_taylorCoeffAt_terms hr hz hf' I)]
  congr 1
  funext J
  rw [map_sub, sub_mul]

theorem taylorCoeffAt_C_mul (c : ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (C c * f) I = c * taylorCoeffAt z f I := by
  unfold taylorCoeffAt
  rw [← tsum_mul_left]
  congr 1
  funext J
  rw [coeff_C_mul, mul_assoc]

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
