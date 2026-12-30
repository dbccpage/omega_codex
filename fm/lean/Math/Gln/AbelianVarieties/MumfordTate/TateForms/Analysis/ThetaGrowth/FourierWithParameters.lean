import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.GaussianFourierDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.Osgood

open Complex Matrix Metric
noncomputable section
namespace MumfordTateTateForms.LG

open MeasureTheory Set

theorem norm_fourier_integral_le_gaussian {s : ℕ} (A : ℝ) (hA : 0 < A) (G : (Fin s → ℂ) → ℂ) (hG : Differentiable ℂ G)
    (hper : ∀ x (l : Fin s → ℤ), G (x + zc l) = G x)
    (hB : ∀ x, ‖G x‖ ≤ Real.exp (A * (1 + ‖x‖ ^ 2))) (m : Fin s → ℤ) :
    ‖∫ x in {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, bFourPhi (-m) G (rc x)‖ ≤
      Real.exp (2 * A - (∑ i, (m i : ℝ) ^ 2) / A) := by
  set S := ∑ i, (m i : ℝ) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← integral_unitCube_shift (bFourPhi (-m) G) (bFourPhi_diff _ G hG) (bFourPhi_per _ G hper)
    (fun i => -((m i : ℝ) / A))]
  have hS' : {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1} = univ.pi fun _ => Ioc (0:ℝ) 1 := by
    ext; simp
  have hvol : (volume : Measure (Fin s → ℝ)) {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1} = 1 := by
    rw [hS']; simp [volume_pi, Measure.pi_pi, Real.volume_Ioc]
  have hpt : ∀ x ∈ {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1},
      ‖bFourPhi (-m) G (rc x + fun i => ((-((m i : ℝ) / A) : ℝ) : ℂ) * I)‖ ≤
        Real.exp (2 * A - S / A) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    set v : Fin s → ℂ := rc x + fun i => ((-((m i : ℝ) / A) : ℝ) : ℂ) * I with hv
    have hre : ∀ i, (v i).re = x i := by intro i; simp [hv, rc]
    have him : ∀ i, (v i).im = -((m i : ℝ) / A) := by intro i; simp [hv, rc]
    rw [bFourPhi_norm]
    have hsum : ∑ i, (((-m) i : ℤ) : ℝ) * (v i).im = S / A := by
      simp only [him, hS, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.neg_apply, Int.cast_neg]; ring
    rw [hsum]
    have hnv : ‖v‖ ^ 2 ≤ 1 + S / A ^ 2 := by
      have hr : ‖v‖ ≤ Real.sqrt (1 + S / A ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        apply Real.le_sqrt_of_sq_le
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hmi : (m i : ℝ) ^ 2 ≤ S :=
          Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ i)
        have h1 : x i * x i ≤ 1 := by nlinarith [(hx i).1, (hx i).2]
        have h2 : -((m i : ℝ) / A) * -((m i : ℝ) / A) ≤ S / A ^ 2 := by
          rw [show -((m i : ℝ) / A) * -((m i : ℝ) / A) = (m i : ℝ) ^ 2 / A ^ 2 by ring]
          exact div_le_div_of_nonneg_right hmi (by positivity)
        linarith
      calc ‖v‖ ^ 2 ≤ (Real.sqrt (1 + S / A ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
        _ = 1 + S / A ^ 2 := Real.sq_sqrt (by positivity)
    have hAS : A * (1 + (1 + S / A ^ 2)) = 2 * A + S / A := by field_simp; ring
    calc Real.exp (-(2 * Real.pi * (S / A))) * ‖G v‖
        ≤ Real.exp (-(2 * Real.pi * (S / A))) * Real.exp (2 * A + S / A) := by
          refine mul_le_mul_of_nonneg_left ((hB v).trans (Real.exp_le_exp.2 ?_)) (Real.exp_pos _).le
          rw [← hAS]; exact mul_le_mul_of_nonneg_left (by linarith) hA.le
      _ = Real.exp (2 * A + S / A - 2 * Real.pi * (S / A)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * A - S / A) := by
          refine Real.exp_le_exp.2 ?_
          have : 0 ≤ S / A := div_nonneg hS0 hA.le
          nlinarith [Real.pi_gt_three]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1})
    (C := Real.exp (2 * A - S / A)) (by rw [hvol]; simp) hpt
  simp only [Measure.real, hvol, ENNReal.toReal_one, mul_one] at this
  exact this

theorem analyticOnNhd_fourier_integral_param {s n : ℕ} (r : ℝ) (F : (Fin n → ℂ) → (Fin s → ℂ) → ℂ)
    (an : AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin s → ℂ) => F w.1 w.2) (ball 0 r ×ˢ Set.univ))
    (m : Fin s → ℤ) :
    AnalyticOnNhd ℂ (fun ξ => ∫ x in {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1},
      bFourPhi m (F ξ) (rc x)) (ball 0 r) := by
  refine osgood_analyticOnNhd_of_differentiableOn isOpen_ball fun ξ₀ hξ₀ => DifferentiableAt.differentiableWithinAt ?_
  set G : (Fin n → ℂ) × (Fin s → ℂ) → ℂ := fun w => F w.1 w.2 with hGdef
  set Q : Set (Fin s → ℝ) := {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1} with hQdef
  have hQ : Q = univ.pi fun _ => Ioc (0:ℝ) 1 := by ext; simp [hQdef]
  have hQm : MeasurableSet Q := by rw [hQ]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hvol : (volume : Measure (Fin s → ℝ)) Q = 1 := by
    rw [hQ]; simp [volume_pi, Measure.pi_pi, Real.volume_Ioc]
  haveI : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
  have hrcc : Continuous (rc : (Fin s → ℝ) → Fin s → ℂ) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hrc : ∀ x ∈ Q, rc x ∈ closedBall (0 : Fin s → ℂ) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [rc, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (hx i).1]; exact (hx i).2
  set e : (Fin s → ℝ) → ℂ := fun x => Complex.exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * rc x i)
    with hedef
  have hec : Continuous e := Complex.continuous_exp.comp (continuous_const.mul
    (continuous_finset_sum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hrcc)))
  have he : ∀ x, ‖e x‖ = 1 := by
    intro x
    have h := bFourPhi_norm m (fun _ => (1:ℂ)) (rc x)
    simp only [bFourPhi, mul_one, norm_one] at h
    show ‖Complex.exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * rc x i)‖ = 1
    rw [h]; simp [rc]
  set U := ball (0 : Fin n → ℂ) r ×ˢ (univ : Set (Fin s → ℂ)) with hUdef
  have hG' : ContinuousOn (fderiv ℂ G) U := an.fderiv.continuousOn
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, closedBall ξ₀ ε ⊆ ball (0 : Fin n → ℂ) r := by
    obtain ⟨ε, ε0, h⟩ := Metric.isOpen_iff.1 isOpen_ball ξ₀ hξ₀
    exact ⟨ε / 2, half_pos ε0, (closedBall_subset_ball (half_lt_self ε0)).trans h⟩
  have hK : IsCompact (closedBall ξ₀ ε ×ˢ closedBall (0 : Fin s → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hG'.mono (prod_mono hε (subset_univ _)))
  set L := ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin s → ℂ) with hLdef
  set F' : (Fin n → ℂ) → (Fin s → ℝ) → (Fin n → ℂ) →L[ℂ] ℂ :=
    fun ξ x => e x • (fderiv ℂ G (ξ, rc x)).comp L with hF'def
  have hdiff : ∀ ξ ∈ closedBall ξ₀ ε, ∀ x,
      HasFDerivAt (fun ξ => bFourPhi m (F ξ) (rc x)) (F' ξ x) ξ := by
    intro ξ hξ x
    have h1 : HasFDerivAt G (fderiv ℂ G (ξ, rc x)) (ξ, rc x) :=
      (an (ξ, rc x) ⟨hε hξ, trivial⟩).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun ξ => (ξ, rc x)) L ξ := hasFDerivAt_prodMk_left (𝕜 := ℂ) ξ (rc x)
    exact (h1.comp ξ h2).const_smul (e x)
  have hcont : ∀ ξ ∈ ball (0 : Fin n → ℂ) r, Continuous fun x => bFourPhi m (F ξ) (rc x) := by
    intro ξ hξ
    have : Continuous fun x => G (ξ, rc x) :=
      an.continuousOn.comp_continuous (continuous_const.prodMk hrcc) fun x => ⟨hξ, trivial⟩
    exact hec.mul this
  have hF'c : Continuous (F' ξ₀) := by
    have : Continuous fun x => fderiv ℂ G (ξ₀, rc x) :=
      hG'.comp_continuous (continuous_const.prodMk hrcc) fun x => ⟨hξ₀, trivial⟩
    exact hec.smul (this.clm_comp continuous_const)
  have hint : IntegrableOn (fun x => bFourPhi m (F ξ₀) (rc x)) Q := by
    have hI : IntegrableOn (fun x => bFourPhi m (F ξ₀) (rc x)) (univ.pi fun _ : Fin s => Icc (0:ℝ) 1) :=
      (hcont ξ₀ hξ₀).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hI.mono_set fun x hx => Set.mem_univ_pi.2 fun i => Ioc_subset_Icc_self (hx i)
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict Q)
    (F := fun ξ x => bFourPhi m (F ξ) (rc x)) (F' := F') (x₀ := ξ₀) (bound := fun _ => M * ‖L‖) (ball_mem_nhds ξ₀ ε0)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hξ₀) fun ξ hξ => (hcont ξ hξ).aestronglyMeasurable)
    hint hF'c.aestronglyMeasurable
    ((ae_restrict_mem hQm).mono fun x hx ξ hξ => by
      show ‖e x • (fderiv ℂ G (ξ, rc x)).comp L‖ ≤ M * ‖L‖
      rw [norm_smul, he, one_mul]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact hM _ ⟨ball_subset_closedBall hξ, hrc x hx⟩)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x ξ hξ => hdiff ξ (ball_subset_closedBall hξ) x)
  exact hD.differentiableAt

theorem fourPar {s n : ℕ} (r A : ℝ) (hA : 0 < A) (F : (Fin n → ℂ) → (Fin s → ℂ) → ℂ)
    (an : AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin s → ℂ) => F w.1 w.2) (ball 0 r ×ˢ Set.univ))
    (per : ∀ ξ ∈ ball (0 : Fin n → ℂ) r, ∀ (m : Fin s → ℤ) x, F ξ (x + zc m) = F ξ x)
    (bd : ∀ ξ ∈ ball (0 : Fin n → ℂ) r, ∀ x, ‖F ξ x‖ ≤ Real.exp (A * (1 + ‖x‖ ^ 2))) :
    ∃ c : (Fin s → ℤ) → Fn n, (∀ m, AnalyticOnNhd ℂ (c m) (ball 0 r)) ∧ ∀ ξ ∈ ball (0 : Fin n → ℂ) r,
      (∀ m, ‖c m ξ‖ ≤ Real.exp (2 * A - (∑ i, (m i : ℝ) ^ 2) / A)) ∧
        ∀ x, HasSum (fun m => c m ξ * exp (2 * Real.pi * I * (zc m ⬝ᵥ x))) (F ξ x) := by
  have hdx : ∀ ξ ∈ ball (0 : Fin n → ℂ) r, Differentiable ℂ (F ξ) := by
    intro ξ hξ x
    have h := (an (ξ, x) ⟨hξ, trivial⟩).differentiableAt.comp x
      ((differentiableAt_const ξ).prodMk differentiableAt_id)
    exact h
  refine ⟨fun m ξ => ∫ x in {x : Fin s → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, bFourPhi (-m) (F ξ) (rc x),
    fun m => analyticOnNhd_fourier_integral_param r F an (-m), fun ξ hξ => ?_⟩
  have hper : ∀ x (l : Fin s → ℤ), F ξ (x + zc l) = F ξ x := fun x l => per ξ hξ l x
  have hbd := fun m => norm_fourier_integral_le_gaussian A hA (F ξ) (hdx ξ hξ) hper (bd ξ hξ) m
  refine ⟨hbd, fun x => ?_⟩
  have h := hasSum_fourier_of_periodic_differentiable (F ξ) (hdx ξ hξ) hper (Real.exp (2 * A)) (1 / A) (by positivity) (fun m => by
    rw [mFourierCoeff_periodicTorusMap]
    refine (hbd m).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring) x
  simp only [mFourierCoeff_periodicTorusMap] at h
  exact h

end MumfordTateTateForms.LG
