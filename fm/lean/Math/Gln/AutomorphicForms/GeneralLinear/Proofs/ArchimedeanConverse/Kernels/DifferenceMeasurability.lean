import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.OnePlace

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LevelKernel₂

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def DD {H : Type} [Group H] (κ : H → ℂ) (N : ℕ) (y x : H) : ℂ := ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)

theorem measurable_iteratedDifference {κ : GL (Fin n) ℝ → ℂ} (hκ : Measurable κ) (N : ℕ) (y : GL (Fin n) ℝ) : Measurable (DD κ N y) := by
  unfold DD
  exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hκ.comp (continuous_const.mul continuous_id).measurable)

theorem DD_comp_Ph_symm (A : UniformInfinitePlaces k ℝ Unit) (κ : GL (Fin n) (EE k) → ℂ) (N : ℕ) (y x : GL (Fin n) ℝ) :
    DD (fun x => κ ((GLSinglePlaceMulEquiv A).symm x)) N y x = DD κ N ((GLSinglePlaceMulEquiv A).symm y) ((GLSinglePlaceMulEquiv A).symm x) := by
  unfold DD; simp only [map_mul, map_inv, map_pow]

theorem kernel_difference_bound [IsTotallyReal k] (A : UniformInfinitePlaces k ℝ Unit) (ν' : Measure (GL (Fin n) ℝ))
    (hI : ∀ F : GL (Fin n) ℝ → ℂ, (IGc volume F ↔ Integrable F ν') ∧ GeneralLinearIntegral volume F = ∫ x, F x ∂ν')
    {κ : GL (Fin n) (EE k) → ℂ} (hκm : Measurable κ) (r : ℕ) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ x : GL (Fin n) ℝ, bn x ≤ K * nm ((GLSinglePlaceMulEquiv A).symm x))
    (hκd : ∀ N : ℕ, ∃ C : ℝ, ∀ y : GL (Fin n) (EE k), ‖y.val - 1‖ ≤ 1 / 2 →
      ∫⁻ x, ‖DD κ N y x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂(ν'.map (GLSinglePlaceMulEquiv (n := n) A).symm) ≤ ENNReal.ofReal (C * ‖y.val - 1‖ ^ N)) :
    Dfc r (fun x => κ ((GLSinglePlaceMulEquiv A).symm x)) := by
  intro N
  obtain ⟨C, hC⟩ := hκd N
  refine ⟨K ^ r * |C|, fun y hy => ?_⟩
  have hm := measurable_iteratedDifference (hκm.comp (cont_Phs A).measurable) N y
  have hbm : Measurable fun x : GL (Fin n) ℝ => bn x ^ r := (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_groupNorm₂.pow r).measurable
  have key : ∫⁻ x, ‖DD (fun x => κ ((GLSinglePlaceMulEquiv A).symm x)) N y x‖ₑ * ENNReal.ofReal (bn x ^ r) ∂ν' ≤
      ENNReal.ofReal (K ^ r * |C| * (∑ i, ∑ j, ‖(y.val - 1) i j‖) ^ N) := by
    have h1 := hC ((GLSinglePlaceMulEquiv A).symm y) (nrm_b A y hy)
    rw [(measurableEmbedding_components A).lintegral_map] at h1
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (K ^ r) * (‖DD κ N ((GLSinglePlaceMulEquiv A).symm y) ((GLSinglePlaceMulEquiv A).symm x)‖ₑ * ENNReal.ofReal (nm ((GLSinglePlaceMulEquiv A).symm x) ^ r)) ∂ν' := by
          refine lintegral_mono fun x => ?_
          rw [DD_comp_Ph_symm, mul_left_comm]
          refine mul_le_mul_right ?_ _
          rw [← ENNReal.ofReal_mul (pow_nonneg hK r), ← mul_pow]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (size_pos_GL x).le (hb x) r)
      _ = ENNReal.ofReal (K ^ r) * ∫⁻ x, ‖DD κ N ((GLSinglePlaceMulEquiv A).symm y) ((GLSinglePlaceMulEquiv A).symm x)‖ₑ * ENNReal.ofReal (nm ((GLSinglePlaceMulEquiv A).symm x) ^ r) ∂ν' :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (K ^ r) * ENNReal.ofReal (C * ‖((GLSinglePlaceMulEquiv A).symm y).val - 1‖ ^ N) := mul_le_mul_right h1 _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hK r), mul_assoc]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK r))
          exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (nrm_a A y) N) (pow_nonneg (norm_nonneg _) N) (abs_nonneg C)
  show IGc volume (fun x => DD (fun x => κ ((GLSinglePlaceMulEquiv A).symm x)) N y x * ((bn x ^ r : ℝ) : ℂ)) ∧
    ‖GeneralLinearIntegral volume (fun x => ((‖DD (fun x => κ ((GLSinglePlaceMulEquiv A).symm x)) N y x‖ * bn x ^ r : ℝ) : ℂ))‖ ≤ _
  constructor
  · rw [(hI _).1]
    refine ⟨(hm.mul (Complex.measurable_ofReal.comp hbm)).aestronglyMeasurable, lt_of_le_of_lt (le_of_eq ?_) (key.trans_lt ENNReal.ofReal_lt_top)⟩
    exact lintegral_congr fun x => by rw [enorm_mul, enorm_ofReal_of_nonneg₂ (pow_nonneg (size_pos_GL x).le r)]
  · rw [(hI _).2, integral_complex_ofReal, Complex.norm_real]
    have h0 : ∀ x : GL (Fin n) ℝ, 0 ≤ ‖DD (fun x => κ ((GLSinglePlaceMulEquiv A).symm x)) N y x‖ * bn x ^ r := fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (size_pos_GL x).le r)
    rw [Real.norm_of_nonneg (integral_nonneg h0), integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) (hm.norm.mul hbm).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (pow_nonneg hK r) (abs_nonneg C)) (pow_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) N)) (le_trans (le_of_eq ?_) key)
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

end GeneralLinearForms.Proofs₂.ConverseKernelExistence
