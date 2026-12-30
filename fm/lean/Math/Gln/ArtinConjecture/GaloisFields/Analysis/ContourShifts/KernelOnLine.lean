import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.ContourRegion
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.DeterminantContourShift
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.PairingLineShift
open ArtinGalois.AW ArtinGalois.BadPairingLineShift

variable {h : ℕ}

theorem vandermonde_det_claim : ArtinGalois.A9.Vdm := by
  intro h p x hp
  have key := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun b : Fin h => if (b : ℕ) < p.natDegree then X ^ (b : ℕ)
      else X ^ ((b : ℕ) - p.natDegree) * p)
    (fun b => by
      split_ifs with hb
      · exact natDegree_X_pow _
      · rw [(monic_X_pow _).natDegree_mul hp, natDegree_X_pow]; omega)
    (fun b => by
      split_ifs
      · exact monic_X_pow _
      · exact (monic_X_pow _).mul hp)
  rw [key]
  congr 1
  ext i b
  simp only [Matrix.of_apply]
  split_ifs <;> simp

def kp (vdm : Bool) (η : Fin h → ℝ → ℂ) (b j : ℝ) (t : Fin h → ℝ) : ℂ :=
  ArtinGalois.A9.kz vdm η 0 (ln b t) * ∏ k, exp (j * ln b t k)

theorem continuous_linePoint₂ (b : ℝ) : Continuous (ln (h := h) b) := by unfold ln; fun_prop

theorem line_mem_region (a b : ℝ) (hab : a ≤ b) (A : Finset (Fin h)) (t : Fin h → ℝ) :
    ln b t ∈ StripLineRegion A a b := by
  intro k
  split_ifs <;> simp [ln, hab]

theorem continuous_kernelOnLine {r : ℕ} (vdm : Bool) {η : Fin h → ℝ → ℂ}
    (hη : ∀ k, ArtinGalois.HankelTransformContinuation.Test h r 1 (η k)) (b j : ℝ) : Continuous (kp vdm η b j) := by
  have hc : ∀ k, Continuous (hat (η k)) := fun k =>
    (ArtinGaloisProofs.DeterminantLineShift.hat_differentiable (hη k).1.continuous
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans (hη k).2.1))).continuous
  unfold kp ArtinGalois.A9.kz ln
  refine (Continuous.mul ?_ ?_).mul ?_
  · cases vdm
    · simpa using continuous_const
    · simp only [if_true]
      refine Continuous.matrix_det (continuous_matrix fun p q => ?_)
      simp only [Matrix.vandermonde_apply]
      fun_prop
  · refine continuous_finsetProd _ fun k _ => ?_
    exact ((hc k).comp (by fun_prop)).mul (by fun_prop)
  · fun_prop

def KernelBoundConstant (h r : ℕ) (j : ℝ) : ℝ :=
  (1 + h.factorial * Real.exp h ^ h) * (Real.exp h * ArtinGaloisProofs.DeterminantLineShift.LineShiftDecayConstant h r * Real.exp j) ^ h

theorem kernelBoundConstant_nonneg (h r : ℕ) (j : ℝ) : 0 ≤ KernelBoundConstant h r j := by
  have := ArtinGaloisProofs.DeterminantLineShift.zero_le_Kd h r
  unfold KernelBoundConstant; positivity

theorem det_le {b : ℝ} (hb1 : b ≤ 1) (t : Fin h → ℝ) :
    ‖(Matrix.vandermonde fun a => exp (ln b t a)).det‖ ≤ h.factorial * Real.exp h ^ h := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp h ^ h) fun σ _ => ?_).trans ?_)
  · rw [norm_mul, norm_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
    · simp only [e, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, norm_neg, norm_one, one_mul]
      refine (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (g := fun _ => Real.exp h) fun k _ => ?_).trans (by simp)
      rw [Matrix.vandermonde_apply, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hk : ((k : ℕ) : ℝ) ≤ h := by exact_mod_cast k.isLt.le
      simp [ln]
      nlinarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]
  · simp [Fintype.card_perm]

theorem norm_kernelOnLine_mul_le {r : ℕ} {C b j : ℝ} (hC : C + 2 ≤ r) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hj : 0 ≤ j)
    (vdm : Bool) {η : Fin h → ℝ → ℂ} (hη : ∀ k, ArtinGalois.HankelTransformContinuation.Test h r 1 (η k)) (t : Fin h → ℝ) :
    ‖kp vdm η b j t‖ * ∏ k, (1 + ‖ln b t k‖) ^ C ≤ KernelBoundConstant h r j * ∏ k, (1 + t k ^ 2)⁻¹ := by
  have hd : ‖(if vdm then (Matrix.vandermonde fun a => exp (ln b t a)).det else (1 : ℂ))‖
      ≤ 1 + h.factorial * Real.exp h ^ h := by
    cases vdm
    · simp only [Bool.false_eq_true, if_false, norm_one]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [if_true]
      linarith [det_le hb1 t]
  have hk : ∀ k, ‖hat (η k) (ln b t k) * exp (j * ln b t k)‖ * (1 + ‖ln b t k‖) ^ C ≤
      Real.exp h * ArtinGaloisProofs.DeterminantLineShift.LineShiftDecayConstant h r * Real.exp j * (1 + t k ^ 2)⁻¹ := by
    intro k
    have h1 := ArtinGaloisProofs.DeterminantLineShift.phi_bound hη (e := fun _ => 0) (fun _ => Nat.zero_le h) j hC k
      (ln b t k) (by simpa [ln] using hb0) (by simpa [ln] using hb1)
    simp only [ArtinGaloisProofs.DeterminantLineShift.phi, Nat.cast_zero, zero_mul, Complex.exp_zero, one_mul] at h1
    refine h1.trans ?_
    have : (ln b t k).im = t k := by simp [ln]
    rw [this]
    gcongr
    · exact mul_nonneg (Real.exp_pos _).le (ArtinGaloisProofs.DeterminantLineShift.zero_le_Kd h r)
    · simp [ln]; nlinarith
  calc ‖kp vdm η b j t‖ * ∏ k, (1 + ‖ln b t k‖) ^ C
      = ‖(if vdm then (Matrix.vandermonde fun a => exp (ln b t a)).det else (1 : ℂ))‖ *
          ∏ k, ‖hat (η k) (ln b t k) * exp (j * ln b t k)‖ * (1 + ‖ln b t k‖) ^ C := by
        simp only [kp, ArtinGalois.A9.kz, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, norm_mul,
          norm_prod, Finset.prod_mul_distrib]
        ring
    _ ≤ (1 + h.factorial * Real.exp h ^ h) *
          ∏ k, Real.exp h * ArtinGaloisProofs.DeterminantLineShift.LineShiftDecayConstant h r * Real.exp j * (1 + t k ^ 2)⁻¹ :=
        mul_le_mul hd (Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => hk k)
          (by positivity) (by positivity)
    _ = _ := by
        simp only [KernelBoundConstant, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

theorem hasDerivAt_param {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : ℂ → α → ℂ)
    (w₀ : ℂ) {ε : ℝ} (hε : 0 < ε) (B : α → ℝ) (hB : Integrable B μ)
    (hm : ∀ w ∈ Metric.closedBall w₀ (2 * ε), AEStronglyMeasurable (g w) μ)
    (hb : ∀ t, ∀ w ∈ Metric.closedBall w₀ (2 * ε), ‖g w t‖ ≤ B t)
    (hd : ∀ t, DifferentiableOn ℂ (fun w => g w t) (Metric.closedBall w₀ (2 * ε))) :
    DifferentiableAt ℂ (fun w => ∫ t, g w t ∂μ) w₀ := by
  have h0 : w₀ ∈ Metric.closedBall w₀ (2 * ε) := Metric.mem_closedBall_self (by linarith)
  have hsub : ∀ w ∈ Metric.ball w₀ ε, Metric.closedBall w ε ⊆ Metric.closedBall w₀ (2 * ε) :=
    fun w hw => Metric.closedBall_subset_closedBall' (by
      have := Metric.mem_ball.mp hw; linarith)
  have hD : ∀ t, ∀ w ∈ Metric.ball w₀ ε, HasDerivAt (fun v => g v t) (deriv (fun v => g v t) w) w :=
    fun t w hw => ((hd t).differentiableAt (mem_of_superset (Metric.closedBall_mem_nhds w hε)
      (hsub w hw))).hasDerivAt
  have hmd : AEStronglyMeasurable (fun t => deriv (fun v => g v t) w₀) μ := by
    have hu : Tendsto (fun n : ℕ => ((ε / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · rw [← Complex.ofReal_zero]
        exact (continuous_ofReal.tendsto 0).comp
          (tendsto_const_div_atTop_nhds_zero_nat ε |>.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp)
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) t => ((ε / (n + 1) : ℝ) : ℂ)⁻¹ • (g (w₀ + ((ε / (n + 1) : ℝ) : ℂ)) t - g w₀ t))
      (fun n => ((hm (w₀ + ((ε / (n + 1) : ℝ) : ℂ)) ?_).sub (hm _ h0)).const_smul
        (((ε / (n + 1) : ℝ) : ℂ)⁻¹))
      (ae_of_all _ fun t => ((hD t w₀ (Metric.mem_ball_self hε)).tendsto_slope_zero).comp hu)
    rw [Metric.mem_closedBall, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine (div_le_self hε.le ?_).trans (by linarith)
    simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g)
    (F' := fun w t => deriv (fun v => g v t) w) (bound := fun t => B t / ε)
    (Metric.ball_mem_nhds w₀ hε) ?_
    (hB.mono' (hm _ h0) (ae_of_all _ fun t => hb t _ h0)) hmd ?_ (hB.div_const ε)
    (ae_of_all _ hD)).2.differentiableAt
  · filter_upwards [Metric.closedBall_mem_nhds w₀ (by linarith : (0 : ℝ) < 2 * ε)] with w hw
    exact hm w hw
  · refine ae_of_all _ fun t w hw => ?_
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε
      ((hd t).diffContOnCl_ball (hsub w hw))
      fun v hv => hb t v (hsub w hw (Metric.sphere_subset_closedBall hv))

end ArtinGaloisProofs.PairingLineShift
