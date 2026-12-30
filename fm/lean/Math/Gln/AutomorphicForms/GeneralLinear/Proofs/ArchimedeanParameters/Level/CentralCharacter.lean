import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.VectorWithLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.Smoothing
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.Fubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.SmoothVectorSmoothing

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {ι : Type} [Fintype ι] {n : ℕ}

theorem ker (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (m : Measure (G k n)) [IsFiniteMeasure m] (A : UniformInfinitePlaces k 𝕜 ι) (i : ι)
    (F : GL (Fin n) 𝕜 → ℂ) (hF : ArchimedeanModels.IsRapidlyIntegrableKernel μ F) (φ : AdelicBoundedContinuous k n) (h : ∀ g' g, ArchimedeanModels.cJ μ A i F (fun y => φ (y * g')) g = 0) (g' g : G k n) :
    ArchimedeanModels.cJ μ A i F (fun y => cv m φ (y * g')) g = 0 := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  have hI : Integrable (fun x : Mx n 𝕜 => ex0 F x / md (of x).det ^ n) (muM μ n n) := by
    have := hF.2 0
    simp only [pow_zero, Complex.ofReal_one, mul_one] at this
    exact this
  let P : G k n → Mx n 𝕜 → ℂ := fun y X => ex0 (fun x => F x * φ (g * jA A i x * (g' * y))) X / md (of X).det ^ n
  have hdet : Continuous (fun y : Mx n 𝕜 => (of y).det) :=
    (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) 𝕜 => y.det)
  have hmd : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _
  have hc : Continuous fun p : G k n × GL (Fin n) 𝕜 => F p.2 * φ (g * jA A i p.2 * (g' * p.1)) :=
    (hF.1.comp continuous_snd).mul (φ.continuous.comp ((continuous_const.mul
      ((GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i).comp continuous_snd)).mul (continuous_const.mul continuous_fst)))
  have hP : Integrable (Function.uncurry P) (m.prod (muM μ n n)) := by
    refine Integrable.mono' ((hI.norm.mul_const ‖φ‖).comp_snd m) ?_ (.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (GeneralLinearForms.Proofs₂.L_j35.measurable_extendByZero_prod _ hc).div ((Complex.measurable_ofReal.comp
        (hmd.measurable.comp (hdet.measurable.comp measurable_snd))).pow_const n)
    · show ‖ex0 (fun x => F x * φ (g * jA A i x * (g' * p.1))) p.2 / md (of p.2).det ^ n‖ ≤ ‖ex0 F p.2 / md (of p.2).det ^ n‖ * ‖φ‖
      unfold ex0
      by_cases hu : IsUnit (of p.2)
      · simp only [dif_pos hu]
        rw [norm_div, norm_div, norm_mul, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _)) (norm_nonneg _)
      · simp only [dif_neg hu]; simp
  have e1 : ∀ X : Mx n 𝕜, ex0 (fun x => F x * cv m φ (g * jA A i x * g')) X / md (of X).det ^ n = ∫ y, P y X ∂m := by
    intro X
    show _ = ∫ y, ex0 (fun x => F x * φ (g * jA A i x * (g' * y))) X / md (of X).det ^ n ∂m
    unfold ex0
    by_cases hu : IsUnit (of X)
    · simp only [dif_pos hu]
      rw [integral_div, integral_const_mul]
      simp only [GeneralLinearForms.Proofs₂.SmoothVectorSmoothing.cv, BoundedContinuousFunction.coe_ofNormedAddCommGroup, mul_assoc]
    · simp only [dif_neg hu]; simp
  unfold ArchimedeanModels.cJ GeneralLinearIntegral
  simp_rw [e1]
  rw [← integral_integral_swap hP]
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
  have := h (g' * y) g
  unfold ArchimedeanModels.cJ GeneralLinearIntegral at this
  simpa only [P] using this

lemma diagonalElement_mul₅ {R : Type} [CommRing R] (j : ℕ) (z w : Rˣ) : (blockScalarDiagonal j (z * w) : GL (Fin n) R) = blockScalarDiagonal j z * blockScalarDiagonal j w := by
  apply Units.ext
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [diagonal_mul_diagonal]
  congr 1; ext a
  split_ifs <;> simp

lemma diagonalElement_one₃ {R : Type} [CommRing R] (j : ℕ) : (blockScalarDiagonal j (1 : Rˣ) : GL (Fin n) R) = 1 := by
  apply Units.ext
  show Matrix.diagonal _ = _
  simp

theorem eta (φ : G k n → ℂ) (hc : ∀ z : (Ad k)ˣ, ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) (g0 : G k n) (h0 : φ g0 ≠ 0) :
    ∃ η : (Ad k)ˣ →* ℂ, ∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g := by
  choose c hc using hc
  refine ⟨⟨⟨c, ?_⟩, fun z w => ?_⟩, hc⟩
  · have := hc 1 g0
    rw [diagonalElement_one₃, one_mul] at this
    exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact this)).symm
  · have := hc (z * w) g0
    rw [diagonalElement_mul₅, mul_assoc, hc z, hc w, ← mul_assoc] at this
    exact (mul_right_cancel₀ h0 this).symm

end GeneralLinearForms.Proofs₂.ParameterLevel
