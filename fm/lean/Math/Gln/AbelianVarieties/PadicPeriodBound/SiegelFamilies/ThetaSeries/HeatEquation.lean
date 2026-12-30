import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
open AH AH.Je
variable {g : ℕ}

theorem thetaSeries_heat_equation {z : JE g} (h : Sieg (of z.1)) (y) {D : JE g →L[ℂ] ℂ} (hD : HasFDerivAt (ser [] y) D z) (k m) :
    4 * Real.pi * I * D (Pi.single k (Pi.single m 1), 0) = ser [k, m] y z := by
  obtain ⟨H, hH, hr⟩ := h.exists_reg
  have c : Continuous fun x : JE g => 2 * H * nm (of x.1 - of z.1) :=
    continuous_const.mul (continuous_matrixNorm₃.comp ((continuous_matrix fun i j =>
      (by fun_prop : Continuous fun x : JE g => x.1 i j)).sub continuous_const))
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.continuousAt (x := z).eventually_lt continuousAt_const (show _ < (1 : ℝ) by simp [nm])).and
      (continuous_snd.norm.continuousAt (x := z).eventually_lt continuousAt_const (lt_add_one ‖z.2‖)))
  have H2 : 1 ≤ 2 * H := by linarith
  have b : ∀ l, ∀ x ∈ Metric.ball z ε, ‖trm [] y l x‖ ≤ _ := fun l x hx =>
    norm_thetaTerm_le₂ le_rfl (hε x hx).2.le (reg_div H2 (hr.near (by linarith) (hε x hx).1.le) _)
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at b
  generalize 8 * (([] : List (Fin g)).length : ℝ) + 8 * (‖z.2‖ + 1) = K at b
  have s := fun K => ((exists_tsum_shiftedIntegerVector_le (g := g) H2 K).choose_spec (fs y)).1
  have b' : ∀ l, ∀ x ∈ Metric.ball z ε, ‖trm [] y l x • lam (shiftedIntegerVector l (fs y))‖
      ≤ 4 * gw (2 * H) (K + 2) (shiftedIntegerVector l (fs y)) := fun l x hx => by
    rw [norm_smul]
    refine (mul_le_mul (b l x hx) (lam_le _) (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [gw, gw, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hz := Metric.mem_ball_self (x := z) e0
  rw [hD.unique (hasFDerivAt_tsum_of_isPreconnected ((s _).mul_left 4) Metric.isOpen_ball
    (convex_ball z ε).isPreconnected (fun l x _ => ?_) b' hz (.of_norm_bounded (s K) fun l => b l z hz) hz)]
  · have := (ContinuousLinearMap.apply ℂ ℂ ((Pi.single k (Pi.single m 1), 0) : JE g)).map_tsum
      (.of_norm_bounded ((s _).mul_left 4) fun l => b' l z hz)
    rw [ContinuousLinearMap.apply_apply] at this
    rw [this, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have : lam (shiftedIntegerVector l (fs y)) (Pi.single k (Pi.single m 1), 0) =
        Real.pi * I * (shiftedIntegerVector l (fs y) k * shiftedIntegerVector l (fs y) m) := by
      rw [lam_apply]; simp [rc, dotProduct, mulVec, Pi.single_apply, ite_apply]
    rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, this]
    simp only [trm, List.map_cons, List.prod_cons, smul_eq_mul, List.map_nil, List.prod_nil]; ring
  · have := (((lam (shiftedIntegerVector l (fs y))).hasFDerivAt (x := x)).add_const
      (Real.pi * I * (((2 : ℂ) • zc l + rc (fs y)) ⬝ᵥ rc (sn y)))).cexp.const_mul
      (([] : List (Fin g)).map fun i => 2 * Real.pi * I * shiftedIntegerVector l (fs y) i).prod
    rwa [smul_smul] at this

theorem c4 : (4 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

theorem analytic_holomorphicTheta {Z : Mat ℂ g} (h : Sieg Z) (y) : AnalyticEverywhere (hth Z y) := fun z =>
  analyticOnNhd_of_differentiableAt_isOpen isOpen_univ (fun z _ => holomorphicTheta_differentiable h y z) z trivial

theorem hasDerivAt_holomorphicTheta_curve {M : ℂ → Mat ℂ g} {W : Mat ℂ g} {u : ℂ → Fin g → ℂ} {u' : Fin g → ℂ} (h : Sieg (M 0)) (y)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (W i j) 0) (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun t => hth (M t) y (u t)) ((4 * Real.pi * I)⁻¹ * ∑ k, ∑ m, W k m * pd k (pd m (hth (M 0) y)) (u 0)
      + ∑ k, u' k * pd k (hth (M 0) y) (u 0)) 0 := by
  obtain ⟨D, hD, e⟩ := ser_deriv (z := (of.symm (M 0), u 0)) h [] y
  have c : HasDerivAt (fun t => ((of.symm (M t), u t) : JE g)) (of.symm W, u') 0 :=
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hM i j).prodMk hu
  have := hD.comp_hasDerivAt (0 : ℂ) c
  simp only [holomorphicTheta_eq_series]
  convert this using 1
  · rfl
  have s : ((of.symm W, u') : JE g) = ∑ k, ∑ m, W k m • (Pi.single k (Pi.single m 1), 0) + ∑ k, u' k • (0, Pi.single k 1) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ite_apply]
  rw [s]
  simp only [map_add, map_sum, map_smul, e, smul_eq_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    have e1 : pd k (pd m (hth (M 0) y)) (u 0) = _ := congrFun (fold_ser h y [k, m]) (u 0)
    rw [e1, ← thetaSeries_heat_equation (z := (of.symm (M 0), u 0)) h y hD]
    have := c4
    field_simp
  · exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun (fold_ser h y [k]) (u 0))

def sh (c : ℂ) (a b : Fin g → ℂ) (f : (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) : ℂ := exp (c + a ⬝ᵥ v) * f (b + v)
variable {f : (Fin g → ℂ) → ℂ} {c : ℂ} {a b : Fin g → ℂ}

theorem analytic_expShift (hf : AnalyticEverywhere f) : AnalyticEverywhere (sh c a b f) := fun z =>
  (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticEverywhere_coordinate j z))).cexp.mul
    ((hf _).comp (f := fun v => b + v) (analyticAt_const.add analyticAt_id))

theorem partialDeriv_expShift (hf : AnalyticEverywhere f) (k) : pd k (sh c a b f) = fun v => a k * sh c a b f v + sh c a b (pd k f) v := by
  funext v
  have h1 := (((dotProductLinearForm₂ a).hasFDerivAt (x := v)).const_add c).cexp
  simp only [dotProductLinearForm_apply] at h1
  have h3 : HasFDerivAt (sh c a b f) _ v := h1.mul ((hf.has (b + v)).comp v ((hasFDerivAt_id v).const_add b))
  unfold pd
  rw [h3.fderiv]; simp [sh, dotProductLinearForm_apply]; ring

theorem partialDeriv_const_mul₂ {z} (hf : DifferentiableAt ℂ f z) (k) : pd k (fun v => c * f v) z = c * pd k f z := by
  rw [partialDeriv_mul (differentiableAt_const c) hf]; simp [pd]

theorem second_partialDeriv_expShift_zero (hf : AnalyticEverywhere f) (k m) : pd k (pd m (sh c a b f)) 0 =
    exp c * (pd k (pd m f) b + a k * pd m f b + a m * pd k f b + a k * a m * f b) := by
  rw [partialDeriv_expShift hf, partialDeriv_add ((analytic_expShift hf 0).differentiableAt.const_mul _) (analytic_expShift (hf.pd m) 0).differentiableAt,
    partialDeriv_const_mul₂ (analytic_expShift hf 0).differentiableAt, partialDeriv_expShift hf, partialDeriv_expShift (hf.pd m)]
  simp [sh]; ring

def ThetaSeriesComplexCharacteristic (Z : Mat ℂ g) (y : Fin (g + g) → ℝ) (x : Fin (g + g) → ℂ) : (Fin g → ℂ) → ℂ :=
  sh (Real.pi * I * (fs x ⬝ᵥ NormalizedPeriodMatrix Z *ᵥ x)) ((2 * Real.pi * I : ℂ) • fs x) (NormalizedPeriodMatrix Z *ᵥ x) (hth Z y)

theorem thetaFunction_heat_equation_curve {M : ℂ → Mat ℂ g} {W : Mat ℂ g} (h : Sieg (M 0)) (hW : W.IsSymm) (y x)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (W i j) 0) : HasDerivAt (fun t => ThetaSeriesComplexCharacteristic (M t) y x 0)
      ((4 * Real.pi * I)⁻¹ * ∑ k, ∑ m, W k m * pd k (pd m (ThetaSeriesComplexCharacteristic (M 0) y x)) 0) 0 := by
  have hu : ∀ i, HasDerivAt (fun t => (NormalizedPeriodMatrix (M t) *ᵥ x) i) ((W *ᵥ fs x) i) 0 := fun i => by
    simp only [periodMatrix_mulVec_eq]
    exact (HasDerivAt.fun_sum fun j _ => (hM i j).mul_const _).add_const _
  have h1 : HasDerivAt (fun t => fs x ⬝ᵥ NormalizedPeriodMatrix (M t) *ᵥ x) (fs x ⬝ᵥ W *ᵥ fs x) 0 :=
    HasDerivAt.fun_sum fun j _ => (hu j).const_mul _
  have := (h1.const_mul (Real.pi * I)).cexp.mul (hasDerivAt_holomorphicTheta_curve h y hM (hasDerivAt_pi.2 hu))
  convert this using 1
  · funext t; simp [ThetaSeriesComplexCharacteristic, sh]
  simp only [ThetaSeriesComplexCharacteristic, second_partialDeriv_expShift_zero (analytic_holomorphicTheta h y)]
  generalize hth (M 0) y = f
  generalize NormalizedPeriodMatrix (M 0) *ᵥ x = b
  generalize cexp _ = E
  generalize fs x = p
  have e1 : ∑ k, ∑ m, W k m * (p k * pd m f b) = ∑ k, (W *ᵥ p) k * pd k f b := by
    rw [Finset.sum_comm]
    simp only [mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [hW.apply k m]; ring
  have e2 : ∑ k, ∑ m, W k m * (p m * pd k f b) = ∑ k, (W *ᵥ p) k * pd k f b := by
    simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have e3 : ∑ k, ∑ m, W k m * (p k * p m) = p ⬝ᵥ W *ᵥ p := by
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have e : ∑ k, ∑ m, W k m * (E * (pd k (pd m f) b + ((2 * Real.pi * I : ℂ) • p) k * pd m f b + ((2 * Real.pi * I : ℂ) • p) m * pd k f b +
      ((2 * Real.pi * I : ℂ) • p) k * ((2 * Real.pi * I : ℂ) • p) m * f b)) = E * (∑ k, ∑ m, W k m * pd k (pd m f) b +
      2 * Real.pi * I * ∑ k, ∑ m, W k m * (p k * pd m f b) + 2 * Real.pi * I * ∑ k, ∑ m, W k m * (p m * pd k f b) +
      (2 * Real.pi * I) ^ 2 * f b * ∑ k, ∑ m, W k m * (p k * p m)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  rw [e, e1, e2, e3]
  have := c4
  have : (Real.pi : ℂ) ≠ 0 := by simp
  field_simp
  ring

end MumfordTateTateForms.LG.LevelRing.D
