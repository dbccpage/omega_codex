import Gln.ArtinConjecture.GaloisFields.RealGroups.WhittakerInjectivity.NormBound
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5_l2c
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

theorem cont_mnorm : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => ArtinGalois.KA.entrywiseNorm M) := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).norm

theorem contAt_inv {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) :
    ContinuousAt (fun y : Matrix (Fin N) (Fin N) ℂ => y⁻¹) x := by
  refine continuousAt_matrix_inv x ?_
  rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hx.ne_zero

theorem contAt_T {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) : ContinuousAt T x :=
  (contAt_inv hx).mul (continuous_id.matrix_map Complex.continuous_conj).continuousAt

theorem continuousAt_inverseNormPower (κ : ℕ) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) : ContinuousAt (InverseNormPower κ) x := by
  have h := ((cont_mnorm.continuousAt.comp (contAt_T hx)).max (continuousAt_const (y := (1 : ℝ)))).pow κ
  exact h.inv₀ (pow_pos (lt_max_of_lt_right one_pos) κ).ne'

theorem continuousAt_transportedFunction {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} (hΦ : Continuous Φ) {x : Matrix (Fin N) (Fin N) ℂ}
    (hx : IsUnit x.det) : ContinuousAt (TransportedFunction Φ) x :=
  hΦ.continuousAt.comp (contAt_T hx)

theorem continuous_transportedFunction_comp {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} (hΦ : Continuous Φ) {X : Type*} [TopologicalSpace X]
    {g : X → Matrix (Fin N) (Fin N) ℂ} (hg : Continuous g) (hu : ∀ z, IsUnit (g z).det) :
    Continuous (fun z => TransportedFunction Φ (g z)) :=
  continuous_iff_continuousAt.2 fun z => (continuousAt_transportedFunction hΦ (hu z)).comp hg.continuousAt

theorem continuous_inverseNormPower_comp (κ : ℕ) {X : Type*} [TopologicalSpace X]
    {g : X → Matrix (Fin N) (Fin N) ℂ} (hg : Continuous g) (hu : ∀ z, IsUnit (g z).det) :
    Continuous (fun z => InverseNormPower κ (g z)) :=
  continuous_iff_continuousAt.2 fun z => (continuousAt_inverseNormPower κ (hu z)).comp hg.continuousAt

theorem continuous_upperColumnUnipotent (j : ℕ) : Continuous (UpperColumnUnipotent (N := N) j) := by
  refine continuous_matrix fun a c => ?_
  simp only [UH_apply_eq_ite]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _))
  · exact continuous_const

theorem continuous_columnUnipotent₅ (j : ℕ) : Continuous (uc (N := N) j) := by
  show Continuous fun d => (1 : Matrix (Fin N) (Fin N) ℂ) + ImaginaryColumnMatrix j d
  refine continuous_const.add (continuous_matrix fun a c => ?_)
  simp only [ImaginaryColumnMatrix, Matrix.of_apply]
  split_ifs
  · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _))
  · exact continuous_const

theorem cont_sd : Continuous (sd (N := N)) := by
  unfold sd
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact continuous_id.matrix_elem i k
  · exact continuous_const

theorem cont_chi {ψ : AddChar ℂ Circle} (hψ : Continuous ψ) : Continuous (chi (N := N) ψ) := by
  unfold chi
  exact Complex.continuous_conj.comp (continuous_subtype_val.comp (hψ.comp cont_sd))

section
variable {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {ψ : AddChar ℂ Circle} {κ : ℕ} {C : ℝ}

theorem integrable_inverseNormPower (j : ℕ) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) (hE : UnipotentNormIntegral κ j x < ∞)
    (c : ℝ) (hc : 0 ≤ c) : Integrable (fun y : UpperColumnIndex N j → ℝ => c * InverseNormPower κ (UpperColumnUnipotent j y * x)) := by
  refine ⟨(continuous_const.mul (continuous_inverseNormPower_comp κ ((continuous_upperColumnUnipotent j).mul continuous_const)
    (fun y => isUnit_det_upperColumnUnipotent_mul j y hx))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg hc (zero_le_Dr _ _))]
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE

theorem integrable_G (hN : 0 < N) (hΦ : Continuous Φ) (hψ : Continuous ψ)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (j : ℕ) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) (hE : UnipotentNormIntegral κ j x < ∞) :
    Integrable (fun y : UpperColumnIndex N j → ℝ => TransportedFunction Φ (UpperColumnUnipotent j y * x) * chi ψ (UpperColumnUnipotent j y)) := by
  refine (integrable_inverseNormPower j hx hE (max C 0) (le_max_right _ _)).mono'
    ((continuous_transportedFunction_comp hΦ ((continuous_upperColumnUnipotent j).mul continuous_const) (fun y => isUnit_det_upperColumnUnipotent_mul j y hx)).mul
      ((cont_chi hψ).comp (continuous_upperColumnUnipotent j))).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_chi, mul_one]
  exact norm_transportedFunction_le hN κ hdec (isUnit_det_upperColumnUnipotent_mul j y hx)

theorem enorm_G_le (hN : 0 < N)
    (hdec : ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (j : ℕ) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) :
    ‖G Φ ψ j x‖ₑ ≤ ENNReal.ofReal (max C 0) * UnipotentNormIntegral κ j x := by
  unfold G
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [UnipotentNormIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [enorm_mul, ← ofReal_norm, ← ofReal_norm, norm_chi, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul (le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal (norm_transportedFunction_le hN κ hdec (isUnit_det_upperColumnUnipotent_mul j y hx))

theorem Eh_eq_lintegral_succ (j : ℕ) (hj : j < N) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) :
    UnipotentNormIntegral κ j x = ∫⁻ d : Fin j → ℝ, UnipotentNormIntegral κ (j + 1) (uc j d * x) := by
  have h := (mergeE_mp (N := N) j hj).lintegral_comp_emb (mergeE j hj).measurableEmbedding
    (fun y => ENNReal.ofReal (InverseNormPower κ (UpperColumnUnipotent j y * x)))
  have hfun : (fun p => ENNReal.ofReal (InverseNormPower κ (UpperColumnUnipotent j (mergeE j hj p) * x))) =
      fun p : (Fin j → ℝ) × (UpperColumnIndex N (j + 1) → ℝ) => ENNReal.ofReal (InverseNormPower κ (UpperColumnUnipotent (j + 1) p.2 * (uc j p.1 * x))) := by
    funext p; rw [mergeE_apply, UH_merge_eq_mul_uc, Matrix.mul_assoc]
  unfold UnipotentNormIntegral
  rw [← h, hfun, lintegral_prod]
  refine (ENNReal.continuous_ofReal.comp (continuous_inverseNormPower_comp κ (((continuous_upperColumnUnipotent (j + 1)).comp continuous_snd).mul
    (((continuous_columnUnipotent₅ j).comp continuous_fst).mul continuous_const)) fun p => ?_)).measurable.aemeasurable
  exact isUnit_det_upperColumnUnipotent_mul _ _ (isUnit_det_columnUnipotent_mul _ _ hx)

theorem Eh_mul_le (hN : 0 < N) (κ j : ℕ) {x k : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det) (hk : IsUnit k.det) :
    UnipotentNormIntegral κ j (x * k) ≤ ENNReal.ofReal (Q k ^ κ) * UnipotentNormIntegral κ j x := by
  unfold UnipotentNormIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg (Q_nonneg k) κ), ← Matrix.mul_assoc]
  exact ENNReal.ofReal_le_ofReal (Dr_mul_le hN κ (isUnit_det_upperColumnUnipotent_mul j y hx) hk)

theorem Eh_succ_lt_top (hN : 0 < N) (j : ℕ) (hj : j < N) {x : Matrix (Fin N) (Fin N) ℂ} (hx : IsUnit x.det)
    (h : UnipotentNormIntegral κ j x < ∞) : UnipotentNormIntegral κ (j + 1) x < ∞ := by
  obtain ⟨d, hd⟩ : ∃ d : Fin j → ℝ, UnipotentNormIntegral κ (j + 1) (uc j d * x) < ∞ := by
    by_contra hc
    push Not at hc
    have : UnipotentNormIntegral κ j x = ∞ := by
      rw [Eh_eq_lintegral_succ j hj hx]
      have h2 : (fun d : Fin j → ℝ => UnipotentNormIntegral κ (j + 1) (uc j d * x)) = fun _ => ∞ :=
        funext fun d => top_le_iff.1 (hc d)
      rw [h2, lintegral_const, ENNReal.top_mul (Measure.measure_univ_ne_zero.2 (NeZero.ne _))]
    exact absurd this h.ne
  have hu := isUnit_det_columnUnipotent_mul j d hx
  have hk : IsUnit ((uc j d * x)⁻¹ * x).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact (hu.ringInverse).mul hx
  have := Eh_mul_le hN κ (j + 1) hu hk
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu] at this
  exact lt_of_le_of_lt this (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd)

end

end ArtinGaloisProofs.a5_l2c
