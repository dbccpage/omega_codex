import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Taylor

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open MvPowerSeries ProP.Comparison Filter Topology Metric
open MumfordTateTateForms (tc)
open scoped WithPiTopology

variable {σ α : Type} [Fintype σ] [DecidableEq σ]

theorem taylorSeries_const_mul_eq_smul {f : (σ → ℂ) → ℂ} (h : AnalyticAt ℂ f 0) (c : ℂ) :
    tc (fun z => c * f z) = c • tc f := ((hasTaylor h).const_mul c).tc_eq.trans (smul_eq_C_mul ..).symm

theorem sum_smul_pderiv {f l : (σ → ℂ) → ℂ} {F L : MvPowerSeries σ ℂ} (hf : HasTaylor f F)
    (hl : HasTaylor l L) {v : σ → ℂ} (h : ∀ z (s : ℂ), f (z + s • v) = Complex.exp (s * l z) * f z) :
    ∑ j, v j • pderiv j F = L * F := by
  simp only [smul_eq_C_mul]
  refine (HasTaylor.sum _ fun j => (hf.hasTaylor_pderiv j).const_mul (v j)).unique (hl.mul hf) ?_
  filter_upwards [hf.analyticAt.eventually_analyticAt] with z hz
  simp only [mul_comm (v _), ← Model.fderiv_eq_sum_partialDeriv_mul, ← hz.differentiableAt.lineDeriv_eq_fderiv,
    lineDeriv, h]
  simp

theorem exists_norm_coeff_le (d : σ →₀ ℕ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, ∀ (f : (σ → ℂ) → ℂ) B,
    (∀ z ∈ ball 0 r, AnalyticAt ℂ f z ∧ ‖f z‖ ≤ B) → ‖coeff d (tc f)‖ ≤ C * B := by
  induction d using WellFoundedLT.induction generalizing r with | _ d ih
  obtain rfl | hd := eq_or_ne d 0
  · refine ⟨1, fun f B h => ?_⟩
    simpa [(hasTaylor (h 0 (mem_ball_self hr)).1).constantCoeff_eq] using (h 0 (mem_ball_self hr)).2
  obtain ⟨e, j, rfl⟩ := Model.exists_eq_add_single hd
  obtain ⟨C, hC⟩ := ih e (lt_add_of_pos_right _ (by simp [pos_iff_ne_zero])) (half_pos hr)
  refine ⟨C * (4 / r), fun f B h => ?_⟩
  have eq : MumfordTateTateForms.partialDerivAt j f = fun z => fderiv ℂ f z (Pi.single j 1) := funext fun z => by
    simp [Model.fderiv_eq_sum_partialDeriv_mul, Pi.single_apply]
  have := hC (MumfordTateTateForms.partialDerivAt j f) ((B + B) / (r / 2)) fun z hz => by
    have sub : ball z (r / 2) ⊆ ball 0 r := ball_subset_ball' (by linarith [mem_ball.1 hz])
    have centre := h z (sub (mem_ball_self (half_pos hr)))
    rw [eq]
    refine ⟨((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : σ → ℂ)).analyticAt _).comp centre.1.fderiv,
      ((fderiv ℂ f z).unit_le_opNorm _ (by simp [Pi.norm_single])).trans ?_⟩
    exact Complex.norm_fderiv_le_div_of_mapsTo_ball (fun w hw => (h w (sub hw)).1.differentiableWithinAt)
      (fun w hw => mem_closedBall_iff_norm.2 (norm_sub_le_of_le (h w (sub hw)).2 centre.2)) (half_pos hr)
  rw [((hasTaylor (h 0 (mem_ball_self hr)).1).hasTaylor_pderiv j).tc_eq, coeff_pderiv, norm_mul] at this
  exact (le_mul_of_one_le_right (norm_nonneg _) (by norm_cast; omega)).trans (this.trans_eq (by ring))

theorem hasSum_taylorSeries_weierstrass {f : α → (σ → ℂ) → ℂ} {F : (σ → ℂ) → ℂ} {u : α → ℝ} (hu : Summable u)
    (hf : ∀ m z, AnalyticAt ℂ (f m) z) (hF : AnalyticAt ℂ F 0)
    (h : ∀ᶠ z in 𝓝 0, (∀ m, ‖f m z‖ ≤ u m) ∧ F z = ∑' m, f m z) : HasSum (fun m => tc (f m)) (tc F) := by
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 (hF.eventually_analyticAt.and h)
  refine WithPiTopology.hasSum_iff_hasSum_coeff.2 fun d => ?_
  obtain ⟨C, hC⟩ := exists_norm_coeff_le d hr
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε C
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_tsum hu (f := f) (s := ball 0 r) fun m z hz => (h z hz).2.1 m) δ hδ] with s hs
  rw [dist_eq_norm', ← map_sum, ← map_sub, ← ((hasTaylor hF).sub (.sum s fun m => hasTaylor (hf m 0))).tc_eq]
  refine (hC _ δ fun z hz => ⟨(h z hz).1.sub (s.analyticAt_fun_sum fun m _ => hf m z), ?_⟩).trans_lt lt
  rw [Pi.sub_apply, (h z hz).2.2, ← dist_eq_norm]
  exact (hs z hz).le

theorem hasSum_taylorSeries_exp {f R : α → (σ → ℂ) → ℂ} {F G : (σ → ℂ) → ℂ} {u : α → ℝ} {t : ℂ} (hu : Summable u)
    (hf : ∀ m z, AnalyticAt ℂ (f m) z) (hR : ∀ m z, AnalyticAt ℂ (R m) z) (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (eF : ∀ z, F z = ∑' m, f m z)
    (eG : ∀ z, G z = ∑' m, Complex.exp (t * R m z) * f m z)
    (h : ∀ᶠ z in 𝓝 0, ∀ m, Real.exp (2 * ‖t * R m z‖) * ‖f m z‖ ≤ u m)
    {Δ : Module.End ℂ (MvPowerSeries σ ℂ)} (cont : Continuous Δ)
    (hΔ : ∀ m j, (Δ ^ j) (tc (f m)) = tc fun z => R m z ^ j * f m z) :
    HasSum (fun j => (t ^ j / j.factorial) • (Δ ^ j) (tc F)) (tc G) := by
  have single := hasSum_taylorSeries_weierstrass hu hf hF (h.mono fun z hz => ⟨fun m =>
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans (hz m), eF z⟩)
  have hv := hu.mul_of_nonneg summable_geometric_two
    (fun m => le_trans (by dsimp; positivity) (h.self_of_nhds m)) fun _ => by dsimp; positivity
  have double := hasSum_taylorSeries_weierstrass (f := fun (v : α × ℕ) z => t ^ v.2 / v.2.factorial * (R v.1 z ^ v.2 * f v.1 z)) hv
    (fun v z => analyticAt_const.fun_mul (((hR v.1 z).fun_pow v.2).fun_mul (hf v.1 z))) hG <| h.mono fun z hz => by
      have bound (v : α × ℕ) :
          ‖t ^ v.2 / v.2.factorial * (R v.1 z ^ v.2 * f v.1 z)‖ ≤ u v.1 * (1 / 2) ^ v.2 := by
        grw [← hz, ← Real.pow_div_factorial_le_exp _ (by positivity) v.2]
        exact le_of_eq (by simp [mul_pow]; field_simp)
      refine ⟨bound, ?_⟩
      rw [eG, (hv.of_norm_bounded bound).tsum_prod]
      refine tsum_congr fun m => ?_
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
      exact tsum_congr fun j => by ring
  refine WithPiTopology.hasSum_iff_hasSum_coeff.2 fun d => ?_
  have swap := (Equiv.prodComm ℕ α).hasSum_iff.2 (WithPiTopology.hasSum_iff_hasSum_coeff.1 double d)
  refine swap.prod_fiberwise fun j => ?_
  have power : Continuous (Δ ^ j) := by
    rw [Module.End.coe_pow]
    exact cont.iterate j
  have := single.map (Δ ^ j) power
  rw [coeff_smul]
  refine ((WithPiTopology.hasSum_iff_hasSum_coeff.1 this d).mul_left _).congr_fun fun m => ?_
  simp [hΔ, taylorSeries_const_mul_eq_smul (((hR m 0).fun_pow j).fun_mul (hf m 0))]

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
