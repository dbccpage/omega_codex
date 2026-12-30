import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma norm_addChar_eq_one₃ (x : 𝕜) : ‖ek x‖ = 1 := by
  unfold ek
  have : (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ) : ℂ) = ((2 * Real.pi * dd 𝕜 * RCLike.re x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma normWeight_pos (x : Fin n → 𝕜) : 0 < nx x := by
  unfold nx
  have : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

lemma continuous_normWeight_rpow (K : ℝ) : Continuous fun x : Fin n → 𝕜 => nx x ^ K := by
  refine Continuous.rpow_const ?_ fun x => Or.inl (normWeight_pos x).ne'
  unfold nx
  exact continuous_const.add (continuous_finset_sum _ fun i _ => ((continuous_apply i).norm).pow 2)

lemma integrable_normWeight_rpow_neg [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (h : Integrable (fun x : Fin n → 𝕜 => nx x ^ (-DegreeMulRankAddOne 𝕜 n) * (1 + ‖x‖)) (Measure.pi fun _ => μ)) :
    Integrable (fun x : Fin n → 𝕜 => nx x ^ (-DegreeMulRankAddOne 𝕜 n)) (Measure.pi fun _ => μ) := by
  refine h.mono' (continuous_normWeight_rpow _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ nx x ^ (-DegreeMulRankAddOne 𝕜 n) := Real.rpow_nonneg (normWeight_pos x).le _
  rw [Real.norm_of_nonneg h0]
  exact le_mul_of_one_le_right h0 (by linarith [norm_nonneg x])

def FirstRowMatrix₅ (x : Fin n → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun a b => if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0

lemma Rw_mul (x y : Fin n → 𝕜) : FirstRowMatrix₅ x * FirstRowMatrix₅ y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = 0
  · subst hc; simp [FirstRowMatrix₅]
  · simp [FirstRowMatrix₅, hc]

lemma rowUnipotent_val_eq_one_add_firstRowMatrix (x : Fin n → 𝕜) : (ur x).val = 1 + FirstRowMatrix₅ x := by
  have hM : (of fun a b : Fin (n + 1) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) = 1 + FirstRowMatrix₅ x := by
    ext a b; simp [FirstRowMatrix₅, Matrix.one_apply]
  have hu : IsUnit (of fun a b : Fin (n + 1) => (if a = b then (1 : 𝕜) else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) := by
    rw [hM]
    refine ⟨⟨1 + FirstRowMatrix₅ x, 1 - FirstRowMatrix₅ x, ?_, ?_⟩, rfl⟩
    · rw [add_mul, mul_sub, mul_sub, Rw_mul]; simp
    · rw [sub_mul, mul_add, mul_add, Rw_mul]; simp
  unfold ur gm
  rw [dif_pos hu]
  exact hM

lemma continuous_ur_apply (a b : Fin (n + 1)) : Continuous fun x : Fin n → 𝕜 => (ur x).val a b := by
  simp only [rowUnipotent_val_eq_one_add_firstRowMatrix, Matrix.add_apply, FirstRowMatrix₅, of_apply]
  refine continuous_const.add ?_
  by_cases ha : a = 0
  · simp only [ha, if_true]
    refine Fin.cases ?_ (fun j => ?_) b
    · exact continuous_const
    · exact continuous_apply j
  · simp only [ha, if_false]; exact continuous_const

lemma continuous_addChar₄ : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))

lemma continuous_addChar_superdiagonal_rowUnipotent (c : 𝕜) : Continuous fun x : Fin n → 𝕜 => ek (-(c * sup 0 (ur x))) := by
  refine continuous_addChar₄.comp (continuous_const.mul ?_).neg
  unfold sup
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
  by_cases h : 0 ≤ a.val ∧ a.val + 1 = b.val
  · simp only [h, and_self, if_true]; exact continuous_ur_apply a b
  · simp only [h, if_false]; exact continuous_const

theorem main : SmoothNormPolynomialGrowth → JapaneseBracketWeightIntegrable → RestrictionFunctionalDerivative → FirstRowIntegralConvergence := by
  intro hk3 hnxi hdres 𝕜 _ _ _ μ n c M l hSD hC hD
  obtain ⟨N, C, hdec⟩ := hD
  have hi := integrable_normWeight_rpow_neg μ (hnxi 𝕜 μ n hSD.1)
  refine ⟨fun F hF => ?_, N, C * ∫ x : Fin n → 𝕜, nx x ^ (-DegreeMulRankAddOne 𝕜 n) ∂Measure.pi fun _ => μ, fun F hF B hB => ?_⟩
  · obtain ⟨_, _, h⟩ := hk3 𝕜 (n + 1) M 0 N
    obtain ⟨B, hB⟩ := (h M (fun i _ => by simp) F hF).1
    refine (hi.const_mul (C * B)).mono' (((hdres 𝕜 n M l hC F hF).1.mul (continuous_addChar_superdiagonal_rowUnipotent c)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_addChar_eq_one₃, mul_one]
    exact hdec F hF B hB x
  · unfold FirstRowIntegral
    have e : C * (∫ x : Fin n → 𝕜, nx x ^ (-DegreeMulRankAddOne 𝕜 n) ∂Measure.pi fun _ => μ) * B = ∫ x : Fin n → 𝕜, C * B * nx x ^ (-DegreeMulRankAddOne 𝕜 n) ∂Measure.pi fun _ => μ := by
      rw [integral_const_mul]; ring
    rw [e]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_addChar_eq_one₃, mul_one]
    exact hdec F hF B hB x

end GeneralLinearForms.Proofs₂.JacquetIntegralContinuity
