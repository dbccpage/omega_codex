import Gln.ForMathlib.Compatibility02.QExpansion

open Filter Topology

namespace GeneralLemmas.LevelOne

section Euler

open Finset PowerSeries

noncomputable def eulerFunction (x : ℂ) : ℂ := ∑' n, (pentagonalSeries ℂ).coeff n * x ^ n

variable {x : ℂ} (hx : ‖x‖ < 1)
include hx

theorem hasSum_eulerFunction_pentagonalSeries : HasSum (fun n ↦ (pentagonalSeries ℂ).coeff n * x ^ n) (eulerFunction x) := by
  refine ((summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded fun n ↦ ?_).hasSum
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    simp
  · simp [coeff_pentagonalSeries_eq_zero ℂ hn]

private theorem hasSum_pair : HasSum (fun k : ℕ ↦ (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1))) (eulerFunction x) := by
  have h := (pentagonal_injective.hasSum_iff fun n hn ↦ by simp [coeff_pentagonalSeries_eq_zero ℂ hn]).2 (hasSum_eulerFunction_pentagonalSeries hx)
  refine ((Equiv.neg ℤ).hasSum_iff.2 h).nat_add_neg_add_one.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, neg_neg, coeff_pentagonalSeries_pentagonal]
  simp [-Int.coe_negOnePow, Int.negOnePow_add, Int.coe_negOnePow_natCast]
  ring

private theorem bound (k n : ℕ) : ‖x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ ≤ ‖x‖ ^ n * Real.exp (1 - ‖x‖)⁻¹ := by
  have anti {a b : ℕ} (le : a ≤ b) : ‖x ^ b‖ ≤ ‖x‖ ^ a := norm_pow x b ▸ pow_le_pow_of_le_one (norm_nonneg _) hx.le le
  refine norm_mul_le_of_le (anti (Nat.le_mul_of_pos_left _ k.succ_pos)) (le_trans ?_ (Real.exp_le_exp.2
    (sum_le_hasSum (range (n + 1)) (fun _ _ ↦ by positivity) (hasSum_geometric_of_lt_one (norm_nonneg x) hx))))
  rw [norm_prod, Real.exp_sum]
  gcongr with i
  exact (norm_sub_le_of_le norm_one.le (anti (a := i) (by omega))).trans (by linarith [Real.add_one_le_exp (‖x‖ ^ i)])

theorem hasProd_eulerFunction : HasProd (fun n ↦ 1 - x ^ (n + 1)) (eulerFunction x) := by
  have geometric := (hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_right
  have multipliable (k : ℕ) : Multipliable fun n ↦ 1 - x ^ (n + k + 1) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable (f := fun n ↦ -x ^ (n + k + 1))
      ((geometric (‖x‖ ^ (k + 1))).summable.congr fun n ↦ by simp [pow_add, mul_assoc])
  have small := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  refine (multipliable 0).hasProd_iff.2 ((Pentagonal.tprod_one_sub_pow small (fun k ↦ (geometric _).summable.of_norm_bounded (bound hx k))
    multipliable (hasSum_pair hx).summable ?_).trans (hasSum_pair hx).tsum_eq)
  apply Tendsto.zero_mul_isBoundedUnder_le
  · refine isBoundedUnder_le_mul_tendsto_zero ⟨1, by simp⟩ (small.comp (tendsto_atTop_mono (fun n ↦ ?_) tendsto_id))
    exact (Nat.le_div_iff_mul_le two_pos).2 (by simp only [id]; nlinarith)
  · exact isBoundedUnder_of ⟨_, fun k ↦ tsum_of_norm_bounded (geometric _) (bound hx k)⟩

end Euler

open UpperHalfPlane hiding I
open Real Complex EisensteinSeries ModularForm Derivative
open scoped Manifold MatrixGroups

private theorem norm_derivative_le {F : ℍ → ℂ} (hF : MDiff F) {z : ℍ} {M : ℝ}
    (hM : ∀ w : ℍ, z.im / 2 ≤ w.im → ‖F w‖ ≤ M) : ‖D F z‖ ≤ M / (π * z.im) := by
  have h2 : 0 < z.im / 2 := half_pos z.im_pos
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) (z.im / 2), z.im / 2 ≤ w.im := fun w hw ↦ by
    have h := (abs_im_le_norm (w - (z : ℂ))).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at h
    linarith [h.1]
  have hbd (w) (hw : w ∈ Metric.sphere (↑z) (z.im / 2)) : ‖(F ∘ ofComplex) w‖ ≤ M := by
    have hwim := him w (Metric.sphere_subset_closedBall hw)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos (h2.trans_le hwim)]
    exact hM _ hwim
  have hd : ‖deriv (F ∘ ofComplex) (z : ℂ)‖ ≤ M / (z.im / 2) :=
    norm_deriv_le_of_forall_mem_sphere_norm_le h2
      ((UpperHalfPlane.mdifferentiable_iff.mp hF).diffContOnCl_ball fun w hw ↦ h2.trans_le (him w hw)) hbd
  calc ‖D F z‖ = (2 * π)⁻¹ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ := by simp [normalizedDerivOfComplex, abs_of_pos pi_pos]
    _ ≤ (2 * π)⁻¹ * (M / (z.im / 2)) := by gcongr
    _ = M / (π * z.im) := by ring

private theorem derivative_isZero {F : ℍ → ℂ} (hF : MDiff F) (hb : IsBoundedAtImInfty F) : IsZeroAtImInfty (D F) := by
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.1 hb
  refine isZeroAtImInfty_iff.2 fun ε hε ↦ ⟨max (2 * A) (M / (π * ε)), fun z hz ↦ ?_⟩
  obtain ⟨hzA, hzε⟩ := max_le_iff.mp hz
  refine (norm_derivative_le hF fun w hw ↦ hMA w (by linarith)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(div_le_iff₀ (show (0 : ℝ) < π * ε by positivity)).mp hzε]

private theorem tendsto_E {k : ℕ} (hk : 3 ≤ k) (even : Even k) : Tendsto (E hk : ℍ → ℂ) atImInfty (𝓝 1) := by
  rw [← E_qExpansion_coeff_zero hk even]
  exact tendsto_atImInfty_of_hasSum_qExpansion (c := fun n ↦ (qExpansion 1 (E hk)).coeff n) one_pos
    (UpperHalfPlane.hasSum_qExpansion one_pos (SlashInvariantFormClass.periodic_comp_ofComplex (E hk) one_mem_strictPeriods_SL)
      (E hk).holo' (ModularFormClass.bdd_at_infty (E hk)))

theorem normalizedDerivOfComplex_E₄ : D E₄ = (3⁻¹ : ℂ) • (E2 * E₄ - E₆) := by
  have two : Tendsto E2 atImInfty (𝓝 1) := tendsto_atImInfty_of_hasSum_qExpansion one_pos fun z ↦ by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using hasSum_qExpansion_E2 (z := z)
  have four : Tendsto E₄ atImInfty (𝓝 1) := tendsto_E _ (by decide)
  have six : Tendsto E₆ atImInfty (𝓝 1) := tendsto_E _ (by decide)
  have limit : Tendsto (serreDerivative (4 : ℤ) E₄) atImInfty (𝓝 (0 - (4 : ℤ) * 12⁻¹ * 1 * 1)) :=
    Tendsto.sub (derivative_isZero E₄.holo' (four.isBigO_one ℝ)) ((two.const_mul _).mul four)
  have slash (γ : SL(2, ℤ)) : serreDerivative (4 : ℤ) E₄ ∣[(6 : ℤ)] γ = serreDerivative (4 : ℤ) E₄ :=
    serreDerivative_slash_invariant (k := 4) E₄.holo' (E₄.slash_action_eq' _ ⟨γ, rfl⟩)
  let F : ModularForm 𝒮ℒ 6 :=
    { toFun := serreDerivative (4 : ℤ) E₄
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ slash γ
      holo' := serreDerivative_mdifferentiable _ E₄.holo'
      bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ (slash γ).symm ▸ limit.isBigO_one ℝ }
  have ne : E₆ ≠ 0 := fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ six) tendsto_const_nhds)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₆ ne).mp (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_six_rank_one) F
  have eq (z) : c * E₆ z = D E₄ z - (4 : ℤ) * 12⁻¹ * E2 z * E₄ z := DFunLike.congr_fun hc z
  have value := tendsto_nhds_unique ((six.const_mul c).congr eq) limit
  ext z
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  push_cast at eq value
  linear_combination E₆ z * value - eq z

theorem normalizedDerivOfComplex_discriminant : D discriminant = E2 * discriminant := by
  ext z
  have hΔ : discriminant ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (ModularForm.eta · ^ 24) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
    simp [discriminant, ofComplex_apply_of_im_pos hw]
  have log := logDeriv_eta_eq_E2 z
  rw [logDeriv_apply, div_eq_iff (eta_ne_zero z.2)] at log
  simp only [normalizedDerivOfComplex, Pi.mul_apply, hΔ.deriv_eq, deriv_fun_pow (differentiableAt_eta_of_mem_upperHalfPlaneSet z.2), log, discriminant]
  field

end GeneralLemmas.LevelOne
