import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.LocalSlice
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.EntryFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
variable {n m : ℕ}

open scoped Matrix.Norms.Operator in
theorem oe : Topology.IsOpenEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := Units.isOpenEmbedding_val

theorem exists_norm_sub_le_near_one {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : GL (Fin n) ℝ, (∀ i j, ‖(x.val - 1) i j‖ ≤ δ) → ‖f x - f 1‖ ≤ η := by
  let _ := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  have h1 : f ⁻¹' Metric.ball (f 1) η ∈ 𝓝 (1 : GL (Fin n) ℝ) := hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hη)
  have h2 : Units.val '' (f ⁻¹' Metric.ball (f 1) η) ∈ 𝓝 ((1 : GL (Fin n) ℝ).val) := (oe.map_nhds_eq 1) ▸ Filter.image_mem_map h1
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  have hx' : x.val ∈ Metric.ball ((1 : GL (Fin n) ℝ).val) δ := by
    rw [Metric.mem_ball, dist_eq_norm, Units.val_one]
    exact lt_of_le_of_lt ((Matrix.norm_le_iff (by positivity)).2 hx) (by linarith)
  obtain ⟨y, hy, e⟩ := hb hx'
  rw [← Units.ext e]
  exact (mem_ball_iff_norm.1 hy).le

theorem mean {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) {η δ : ℝ} (hη : 0 ≤ η) (hδ : ∀ x : GL (Fin n) ℝ, (∀ i j, ‖(x.val - 1) i j‖ ≤ δ) → ‖f x - f 1‖ ≤ η)
    {b : GL (Fin n) ℝ → ℝ} (hp : ∀ x, 0 ≤ b x) (hs : ∀ x, b x ≠ 0 → ∀ i j, ‖(x.val - 1) i j‖ ≤ δ)
    (hi : IGc volume (fun x => (b x : ℂ))) (h1 : GeneralLinearIntegral volume (fun x => (b x : ℂ)) = 1) : ‖GeneralLinearIntegral volume (fun x => f x * b x) - f 1‖ ≤ η := by
  set D : Mx n ℝ → ℂ := fun x => ex0 (fun x => (b x : ℂ)) x / md (of x).det ^ n with hD
  have hDi : Integrable D (muM volume n n) := hi
  have hDn : ∀ x, D x = ((‖D x‖ : ℝ) : ℂ) := by
    intro x
    have : D x = (((if h : IsUnit (of x) then b h.unit else 0) / md (of x).det ^ n : ℝ) : ℂ) := by
      simp only [hD, ex0]; split_ifs <;> push_cast <;> rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg]
    refine div_nonneg ?_ (pow_nonneg (by unfold md; positivity) _)
    split_ifs
    · exact hp _
    · exact le_rfl
  have hn1 : ∫ x, ‖D x‖ ∂muM volume n n = 1 := by
    have : ∫ x, D x ∂muM volume n n = 1 := h1
    rw [integral_congr_ae (Eventually.of_forall hDn)] at this
    have h3 := integral_ofReal (𝕜 := ℂ) (μ := muM volume n n) (f := fun x => ‖D x‖)
    have h4 := h3.symm.trans this
    have h5 := congrArg Complex.re h4
    simpa using h5
  have hpt : ∀ x, ‖ex0 f x * D x - f 1 * D x‖ ≤ η * ‖D x‖ := by
    intro x
    rw [← sub_mul, norm_mul]
    by_cases h0 : D x = 0
    · rw [h0]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hu : IsUnit (of x) := by
        by_contra hu
        exact h0 (by simp only [hD, ex0, dif_neg hu, zero_div])
      have hb : b hu.unit ≠ 0 := by
        intro e
        exact h0 (by simp only [hD, ex0, dif_pos hu, e]; simp)
      simp only [ex0, dif_pos hu]
      exact hδ _ (hs _ hb)
  have hfi : Integrable (fun x => ex0 f x * D x) (muM volume n n) := by
    have hm : AEStronglyMeasurable (fun x => ex0 f x * D x) (muM volume n n) :=
      (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.measurable_extendByZero₂ f hf).aestronglyMeasurable.mul hDi.1
    refine ((hDi.norm.const_mul (η + ‖f 1‖))).mono' hm (Eventually.of_forall fun x => ?_)
    have := hpt x
    have h2 : ‖ex0 f x * D x‖ ≤ ‖ex0 f x * D x - f 1 * D x‖ + ‖f 1 * D x‖ := by
      simpa using norm_add_le (ex0 f x * D x - f 1 * D x) (f 1 * D x)
    rw [norm_mul (f 1)] at h2
    linarith
  have e : GeneralLinearIntegral volume (fun x => f x * b x) - f 1 = ∫ x, (ex0 f x * D x - f 1 * D x) ∂muM volume n n := by
    rw [integral_sub hfi (hDi.const_mul _), integral_const_mul]
    have : ∫ x, D x ∂muM volume n n = 1 := h1
    rw [this, mul_one]
    congr 1
    unfold GeneralLinearIntegral
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hD, GeneralLinearForms.Proofs₂.MatrixDerivatives.extendZero_mul₄, mul_div_assoc]
  rw [e]
  refine (norm_integral_le_of_norm_le (hDi.norm.const_mul η) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, hn1, mul_one]

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
