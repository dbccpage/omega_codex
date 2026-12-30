import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralParameterContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma norm_archimedeanAddChar (x : 𝕜) : ‖ek x‖ = 1 := by
  unfold ek
  have : (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ) : ℂ) = ((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma zero_lt_normWeight (x : Fin n → 𝕜) : 0 < nx x := by
  unfold nx
  have : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

lemma continuous_normWeight_rpow_const (K : ℝ) : Continuous fun x : Fin n → 𝕜 => nx x ^ K := by
  refine Continuous.rpow_const ?_ fun x => Or.inl (zero_lt_normWeight x).ne'
  unfold nx
  exact continuous_const.add (continuous_finset_sum _ fun i _ => ((continuous_apply i).norm).pow 2)

lemma integrable_normWeight_rpow_neg_of_mul [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (h : Integrable (fun x : Fin n → 𝕜 => nx x ^ (-DegreeMulRankAddOne 𝕜 n) * (1 + ‖x‖)) (Measure.pi fun _ => μ)) :
    Integrable (fun x : Fin n → 𝕜 => nx x ^ (-DegreeMulRankAddOne 𝕜 n)) (Measure.pi fun _ => μ) := by
  refine h.mono' (continuous_normWeight_rpow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ nx x ^ (-DegreeMulRankAddOne 𝕜 n) := Real.rpow_nonneg (zero_lt_normWeight x).le _
  rw [Real.norm_of_nonneg h0]
  exact le_mul_of_one_le_right h0 (by linarith [norm_nonneg x])

theorem main : JapaneseBracketWeightIntegrable → FirstRowIntegralExplicitBound := by
  intro hnxi 𝕜 _ _ _ μ n c M l N C hSD hdec F hF B hB
  have hi := integrable_normWeight_rpow_neg_of_mul μ (hnxi 𝕜 μ n hSD.1)
  unfold FirstRowIntegral
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_archimedeanAddChar, mul_one]
  exact hdec F hF B hB x

end GeneralLinearForms.Proofs₂.JacquetIntegralParameterContinuity
