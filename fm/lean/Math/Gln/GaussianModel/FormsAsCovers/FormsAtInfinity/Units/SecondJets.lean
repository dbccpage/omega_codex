import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Jet

noncomputable section

set_option maxSynthPendingDepth 3

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : W → ℝ} {x : W}

abbrev Jets (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := (W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ)

def jet (f : W → ℝ) (x : W) : Jets W := (fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)

def square (ℓ : W →L[ℝ] ℝ) : Jets W := (0, ℓ.smulRight ℓ)

theorem hasFDerivAt_two (h : ContDiffAt ℝ 2 f x) : (∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y) ∧ HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
  ⟨(h.eventually (by simp)).mono fun _ h => (h.differentiableAt (by simp)).hasFDerivAt, ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt⟩

theorem jet_eq {f' Q} (a : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y : W →L[ℝ] ℝ) y) (b : HasFDerivAt (𝕜 := ℝ) (F := W →L[ℝ] ℝ) f' Q x) : jet f x = (f' x, Q) :=
  Prod.ext a.self_of_nhds.fderiv (b.congr_of_eventuallyEq (a.mono fun _ h => h.fderiv)).fderiv

theorem jet_congr (h : f =ᶠ[𝓝 x] g) : jet f x = jet g x := Prod.ext h.fderiv_eq h.fderiv.fderiv_eq

theorem jet_linear (ℓ : W →L[ℝ] ℝ) (c : ℝ) : jet (fun y => ℓ y - c) x = (ℓ, 0) := jet_eq (f' := fun _ => ℓ) (.of_forall fun _ => ℓ.hasFDerivAt.sub_const c) (hasFDerivAt_const _ _)

theorem jet_const (c : ℝ) : jet (fun _ => c) x = 0 := by simp [jet]

theorem jet_add (h : ContDiffAt ℝ 2 f x) (k : ContDiffAt ℝ 2 g x) : jet (fun y => f y + g y) x = jet f x + jet g x :=
  jet_eq (f' := fun y => fderiv ℝ f y + fderiv ℝ g y) (((hasFDerivAt_two h).1.and (hasFDerivAt_two k).1).mono fun _ h => h.1.add h.2) ((hasFDerivAt_two h).2.add (hasFDerivAt_two k).2)

theorem jet_comp (h : ContDiffAt ℝ 2 f x) {u u' : ℝ → ℝ} {c} (a : ∀ᶠ s in 𝓝 (f x), HasDerivAt u (u' s) s) (b : HasDerivAt u' c (f x)) :
    jet (fun y => u (f y)) x = u' (f x) • jet f x + c • square (jet f x).1 := by
  obtain ⟨p, q⟩ := hasFDerivAt_two h
  rw [jet_eq (f := fun y => u (f y)) (f' := fun y => u' (f y) • fderiv ℝ f y) ((p.and (h.continuousAt.eventually a)).mono fun y h => h.2.comp_hasFDerivAt y h.1) ((b.comp_hasFDerivAt x p.self_of_nhds).smul q)]
  ext <;> simp [jet, square, mul_assoc]

theorem jet_const_mul (h : ContDiffAt ℝ 2 f x) (c : ℝ) : jet (fun y => c * f y) x = c • jet f x := by
  simpa using jet_comp h (u' := fun _ => c) (.of_forall fun _ => hasDerivAt_const_mul c) (hasDerivAt_const _ _)

theorem jet_log (L : W →L[ℝ] ℂ) (h : L x ≠ 0) : ContDiffAt ℝ 2 (fun y => Real.log ‖L y‖) x ∧ (∀ u, (jet (fun y => Real.log ‖L y‖) x).1 u = (L u / L x).re) ∧
    ∀ u v, (jet (fun y => Real.log ‖L y‖) x).2 u v = -(L u / L x * (L v / L x)).re := by
  let T : ℂ →L[ℝ] W →L[ℝ] ℝ := Complex.reCLM.smulRight (Complex.reCLM.comp L) - Complex.imCLM.smulRight (Complex.imCLM.comp L)
  have hT (c u) : T c u = (L u * c).re := by simp [T]; ring
  have := jet_eq (f := fun y => Real.log ‖L y‖) (f' := fun y => T (L y)⁻¹) ((L.continuous.continuousAt.eventually_ne h).mono fun y n => by
    refine ((((L.hasFDerivAt (x := y)).norm_sq.log (by simpa)).const_mul 2⁻¹).congr_of_eventuallyEq (.of_forall fun y => by simp)).congr_fderiv ?_
    ext u; simp [hT, Complex.sq_norm]; ring) (T.hasFDerivAt.comp x ((hasDerivAt_inv h).comp_hasFDerivAt x L.hasFDerivAt))
  refine ⟨(L.contDiff.contDiffAt.norm ℝ h).log (by simpa), fun u => by rw [this, hT]; rfl, fun u v => ?_⟩
  rw [this, ContinuousLinearMap.comp_apply, hT, ← Complex.neg_re]; congr 1; simp; ring

section Integral

variable [FiniteDimensional ℝ W] {φ : ℂ → ℝ} (c : Continuous φ) (k : HasCompactSupport φ)
include c k

theorem hasFDerivAt_mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → W → E} (s : ContDiff ℝ ∞ fun z : ℂ × W => F z.1 z.2) :
    (ContDiff ℝ ∞ fun z : ℂ × W => fderiv ℝ (F z.1) z.2) ∧ ∀ x, HasFDerivAt (fun y => ∫ w, φ w • F w y) (∫ w, φ w • fderiv ℝ (F w) x) x := by
  have d : ContDiff ℝ ∞ fun z : ℂ × W => fderiv ℝ (F z.1) z.2 := ContDiff.fderiv (f := fun z : ℂ × W => F z.1) (s.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl
  refine ⟨d, fun x => ?_⟩
  obtain ⟨C, b⟩ := (k.isCompact.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn d.continuous.continuousOn
  have c0 (y) : Continuous fun w => φ w • F w y := c.smul (s.continuous.comp (.prodMk_left y))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y w => φ w • fderiv ℝ (F w) y) (bound := fun w => ‖φ w‖ * C) (Metric.closedBall_mem_nhds x one_pos)
    (.of_forall fun y => (c0 y).aestronglyMeasurable) ((c0 x).integrable_of_hasCompactSupport k.smul_right) (c.smul (d.continuous.comp (.prodMk_left x))).aestronglyMeasurable
    (.of_forall fun w y m => ?_) ((c.integrable_of_hasCompactSupport k).norm.mul_const C)
    (.of_forall fun w y _ => ((s.comp (contDiff_prodMk_right w)).differentiable (by simp) y).hasFDerivAt.const_smul (φ w))
  by_cases z : φ w = 0
  · simp [z]
  · rw [norm_smul]; gcongr; exact b (w, y) ⟨subset_tsupport _ z, m⟩

theorem jet_mean {F : ℂ → W → ℝ} (s : ContDiff ℝ ∞ fun z : ℂ × W => F z.1 z.2) (x) : ContDiffAt ℝ 2 (fun y => ∫ w, φ w • F w y) x ∧
    (Continuous fun w => jet (F w) x) ∧ jet (fun y => ∫ w, φ w • F w y) x = ∫ w, φ w • jet (F w) x := by
  obtain ⟨s1, d1⟩ := hasFDerivAt_mean c k s
  obtain ⟨s2, d2⟩ := hasFDerivAt_mean c k (F := fun w => fderiv ℝ (F w)) s1
  obtain ⟨-, d3⟩ := hasFDerivAt_mean c k (F := fun w => fderiv ℝ (fderiv ℝ (F w))) s2
  have cont : Continuous fun w => jet (F w) x := (s1.continuous.prodMk s2.continuous).comp (.prodMk_left x)
  refine ⟨((contDiff_succ_iff_hasFDerivAt (n := 1)).2 ⟨_, contDiff_one_iff_hasFDerivAt.2 ⟨_, continuous_iff_continuousAt.2 fun x => (d3 x).continuousAt, d2⟩, d1⟩).contDiffAt, cont, ?_⟩
  have i : Integrable fun w => φ w • jet (F w) x := (c.smul cont).integrable_of_hasCompactSupport k.smul_right
  rw [jet_eq (.of_forall d1) (d2 x)]; exact (integral_pair i.fst i.snd).symm

end Integral

theorem strict_taylor (h : ContDiffAt ℝ 2 f x) {ε : ℝ} (e : 0 < ε) : ∃ N ∈ 𝓝 x, ∀ a ∈ N, ∀ b ∈ N,
    |f b - f a - fderiv ℝ f a (b - a) - (jet f x).2 (b - a) (b - a) / 2| ≤ ε * ‖b - a‖ ^ 2 := by
  have cont := ((h.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨r, r0, ev⟩ := Metric.nhds_basis_ball.eventually_iff.1 ((h.eventually (by simp)).and (cont.eventually_mem (Metric.closedBall_mem_nhds _ e)))
  refine ⟨_, Metric.ball_mem_nhds x r0, fun a ha b hb => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, b = a + u := ⟨b - a, by simp⟩
  have d (s : ℝ) (l : s ∈ Icc 0 1) : HasDerivAt (fun s : ℝ => f (a + s • u) - s * fderiv ℝ f a u - s ^ 2 * ((jet f x).2 u u / 2))
      ((fderiv ℝ f (a + s • u) - fderiv ℝ f a - (jet f x).2 (a + s • u - a)) u) s := by
    refine (((((ev ((convex_ball x r).add_smul_mem ha hb l)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id' s).smul_const u).const_add a)).sub
      ((hasDerivAt_id s).mul_const _)).sub ((hasDerivAt_pow 2 s).mul_const _)).congr_deriv ?_
    simp; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ε * ‖u‖ * ‖u‖) (fun s l => (d s l).hasDerivWithinAt) fun s hs => by
    refine abs_apply_le (((convex_ball x r).norm_image_sub_le_of_norm_fderiv_le' (f := fderiv ℝ f) (fun y m => (hasFDerivAt_two (ev m).1).2.differentiableAt)
      (fun y m => mem_closedBall_iff_norm.1 (ev m).2) ha ((convex_ball x r).add_smul_mem ha hb ⟨hs.1, hs.2.le⟩)).trans ?_) _
    gcongr
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]; exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
  rw [add_sub_cancel_left]
  refine (le_of_eq_of_le ?_ this).trans_eq (by ring)
  rw [Real.norm_eq_abs]; congr 1; simp; ring

theorem fderiv_of_touch (d : DifferentiableAt ℝ f x) {ε : ℝ} (h : ∀ᶠ y in 𝓝 x, f x ≤ f y + ε * ‖y - x‖ ^ 2) : fderiv ℝ f x = 0 := by
  have : HasFDerivAt (fun y => ‖y - x‖ ^ 2) (0 : W →L[ℝ] ℝ) x := .of_isLittleO (by simpa using Asymptotics.isLittleO_pow_sub_sub x one_lt_two)
  simpa using IsLocalMin.hasFDerivAt_eq_zero (h.mono fun _ h => by simpa using h) (d.hasFDerivAt.add (this.const_mul ε))

theorem stable_touch {F : W × W → ℝ} (s : ContDiffAt ℝ 2 F (x, x)) {ε : ℝ} (e : 0 < ε) (h : ∀ᶠ y in 𝓝 x, F (x, x) ≤ F (x, y) + ε * ‖y - x‖ ^ 2) :
    ∃ N ∈ 𝓝 x, ∀ a ∈ N, |F (a, a)| ≤ |F (x, x)| + 1 ∧ ∃ ℓ : W →L[ℝ] ℝ, ‖ℓ‖ ≤ 3 * ε ∧ ∀ b ∈ N, F (a, a) + ℓ (b - a) ≤ F (a, b) + 3 * ε * ‖b - a‖ ^ 2 := by
  obtain ⟨N, mem, t⟩ := strict_taylor s e
  obtain ⟨V, hV, sub⟩ := mem_prod_self_iff.1 (nhds_prod_eq (x := x) (y := x) ▸ mem)
  replace t (a) (ha : a ∈ V) (b) (hb : b ∈ V) := t (a, a) (sub ⟨ha, ha⟩) (a, b) (sub ⟨ha, hb⟩)
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at t
  have d := HasFDerivAt.comp (f := fun y : W => (x, y)) x (s.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) x x)
  have z := d.fderiv.symm.trans (fderiv_of_touch d.differentiableAt h)
  have low (v) : -(2 * ε * ‖v‖ ^ 2) ≤ (jet F (x, x)).2 (0, v) (0, v) / 2 := by
    have lim := (show Continuous fun r : ℝ => x + r • v by fun_prop).tendsto' 0 x (by simp)
    obtain ⟨r, ⟨a, b⟩, r0 : 0 < r⟩ := (((lim.eventually (h.and hV)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have := (abs_le.1 (t x (mem_of_mem_nhds hV) _ b)).2
    rw [show fderiv ℝ F (x, x) (0, x + r • v - x) = 0 from DFunLike.congr_fun z _] at this
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r0.le] at a this
    simp only [← Prod.smul_zero_mk, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    exact le_of_mul_le_mul_left (by linarith) (pow_pos r0 2)
  have diag : Tendsto (fun a : W => (a, a)) (𝓝 x) (𝓝 (x, x)) := tendsto_id.prodMk_nhds tendsto_id
  have e1 := (s.continuousAt.abs.tendsto.comp diag).eventually_le_const (lt_add_one _)
  have e2 := (((s.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_comp (continuousAt_const (y := ContinuousLinearMap.inr ℝ W W))).norm.tendsto.comp diag).eventually_le_const
    (u := 3 * ε) (by rw [z]; simpa)
  exact ⟨_, inter_mem hV (e1.and e2), fun a ha => ⟨ha.2.1, _, ha.2.2, fun b hb => by
    change _ + fderiv ℝ F (a, a) (0, b - a) ≤ _
    linarith [(abs_le.1 (t a ha.1 b hb.1)).1, low (b - a)]⟩⟩

end FormsAsCovers.Infinity.Unit
