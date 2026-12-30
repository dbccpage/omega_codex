import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.ExponentLoweringOperator

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetNormLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma normWeight_pos₂ (x : Fin n → 𝕜) : 0 < nx x := by
  unfold nx
  have : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

lemma continuous_normWeight_rpow₂ (K : ℝ) : Continuous fun x : Fin n → 𝕜 => nx x ^ K := by
  refine Continuous.rpow_const ?_ fun x => Or.inl (normWeight_pos₂ x).ne'
  unfold nx
  exact continuous_const.add (continuous_finset_sum _ fun i _ => ((continuous_apply i).norm).pow 2)

lemma one_add_norm_sq_div_two_le_normWeight (x : Fin n → 𝕜) : (1 + ‖x‖) ^ 2 / 2 ≤ nx x := by
  have hS : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have h1 : ‖x‖ ≤ √(∑ i, ‖x i‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h2 : ‖x‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
    calc ‖x‖ ^ 2 ≤ (√(∑ i, ‖x i‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := Real.sq_sqrt hS
  unfold nx
  nlinarith [sq_nonneg (‖x‖ - 1)]

theorem main : JapaneseBracketWeightIntegrable := by
  intro 𝕜 _ _ _ μ n hμ
  set K := DegreeMulRankAddOne 𝕜 n with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; unfold DegreeMulRankAddOne
    have : (0 : ℝ) ≤ (dd 𝕜 : ℝ) * n := by positivity
    linarith
  have hfr : (Module.finrank ℝ (Fin n → 𝕜) : ℝ) < 2 * K - 1 := by
    rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hK]; unfold DegreeMulRankAddOne dd
    push_cast
    have : (0 : ℝ) ≤ (n : ℝ) * (Module.finrank ℝ 𝕜 : ℝ) := by positivity
    nlinarith
  have hi := (integrable_one_add_norm (μ := Measure.pi fun _ : Fin n => μ) hfr).const_mul ((2 : ℝ) ^ K)
  refine hi.mono' ((continuous_normWeight_rpow₂ _).mul (continuous_const.add continuous_norm)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  set a := 1 + ‖x‖ with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [norm_nonneg x]
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ nx x ^ (-K) := Real.rpow_nonneg (normWeight_pos₂ x).le _
  rw [Real.norm_of_nonneg (mul_nonneg h0 ha0.le)]
  have h1 : nx x ^ (-K) ≤ (a ^ 2 / 2) ^ (-K) := Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_norm_sq_div_two_le_normWeight x) (by linarith)
  have h2 : (a ^ 2 / 2) ^ (-K) = 2 ^ K * a ^ (-(2 * K)) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    congr 1
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha0.le]
    congr 1
    push_cast; ring
  have h3 : a ^ (-(2 * K)) * a = a ^ (-(2 * K - 1)) := by
    rw [← Real.rpow_add_one ha0.ne']
    congr 1; ring
  calc nx x ^ (-K) * a ≤ (2 ^ K * a ^ (-(2 * K))) * a := by rw [← h2]; exact mul_le_mul_of_nonneg_right h1 ha0.le
    _ = 2 ^ K * a ^ (-(2 * K - 1)) := by rw [mul_assoc, h3]

end GeneralLinearForms.Proofs₂.JacquetNormLowerBound
