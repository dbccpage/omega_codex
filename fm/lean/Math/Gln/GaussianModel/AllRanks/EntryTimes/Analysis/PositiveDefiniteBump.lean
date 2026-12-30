import Gln.GaussianModel.AllRanks.TestFunctions.SchwartzSeminorms

noncomputable section

namespace Grand.Entry

open MeasureTheory Real Metric
open scoped SchwartzMap Convolution ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ℝ}

def subst (A : E ≃L[ℝ] E) (f : 𝓢(E, ℝ)) : 𝓢(E, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A f

@[simp] theorem subst_apply (A : E ≃L[ℝ] E) (f u) : subst A f u = f (A u) := rfl

def stretch (w : ℝ) (f : 𝓢(E, ℝ)) : 𝓢(E, ℝ) := if h : w = 0 then 0 else subst (ContinuousLinearEquiv.smulLeft (Units.mk0 w h)⁻¹) f

theorem stretch_apply (hw : w ≠ 0) (f : 𝓢(E, ℝ)) (u) : stretch w f u = f (w⁻¹ • u) := by
  rw [stretch, dite_eq_right hw]; rfl

theorem size_stretch_le (hw : 0 < w) {f g : 𝓢(E, ℝ)} {a : E} (h : ∀ u, g u = f (w⁻¹ • (u - a))) (k : ℕ) :
    Schwartz.size k g ≤ ((1 + ‖a‖ + w) * (1 + w⁻¹)) ^ k * Schwartz.size k f := by
  refine Schwartz.size_le_iff.2 fun j hj u => ?_
  have h1 := Schwartz.size_le_iff.1 (le_refl (Schwartz.size k f)) j hj (w⁻¹ • (u - a))
  have h2 : 1 + ‖u‖ ≤ (1 + ‖a‖ + w) * (1 + ‖w⁻¹ • (u - a)‖) := by
    have : ‖u - a‖ = w * ‖w⁻¹ • (u - a)‖ := by simp [norm_smul, abs_of_pos hw, hw.ne']
    nlinarith [norm_le_insert' u a, norm_nonneg a, norm_nonneg (w⁻¹ • (u - a))]
  have h3 : w⁻¹ ^ j ≤ (1 + w⁻¹) ^ k :=
    (pow_le_pow_left₀ (by positivity) (by simp) j).trans (pow_le_pow_right₀ (by simp [hw.le]) hj)
  rw [show ⇑g = fun u => (fun x => f (w⁻¹ • x)) (u - a) from funext h, iteratedFDeriv_comp_sub (f := fun x => f (w⁻¹ • x)),
    iteratedFDeriv_comp_const_smul _ (f.smooth j), norm_smul, norm_pow, norm_of_nonneg (inv_pos.2 hw).le]
  grw [h2, h3, ← h1]
  exact le_of_eq (by simp only [mul_pow]; ring)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def cosine (f : E → ℝ) (ξ : E →L[ℝ] ℝ) : ℝ := ∫ u, cos (ξ u) * f u

section

variable {f g : E → ℝ} (ξ : E →L[ℝ] ℝ)

theorem integrable_cos_mul (hf : Integrable f) : Integrable fun u => cos (ξ u) * f u :=
  hf.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => abs_cos_le_one _)

theorem integrable_sin_mul (hf : Integrable f) : Integrable fun u => sin (ξ u) * f u :=
  hf.bdd_mul (c := 1) (by fun_prop) (.of_forall fun _ => abs_sin_le_one _)

theorem integral_sin_mul (even : ∀ u, f (-u) = f u) : ∫ u, sin (ξ u) * f u = 0 := by
  have := integral_neg_eq_self (fun u => sin (ξ u) * f u) volume
  simp only [map_neg, sin_neg, even, neg_mul, integral_neg] at this
  linarith

theorem cosine_le (hf : Integrable f) (pos : ∀ u, 0 ≤ f u) : cosine f ξ ≤ ∫ u, f u :=
  integral_mono (integrable_cos_mul ξ hf) hf fun u => mul_le_of_le_one_left (pos u) (cos_le_one _)

theorem cosine_mul (c : ℝ) : cosine (fun u => c * f u) ξ = c * cosine f ξ := by
  simp only [cosine, mul_left_comm _ c, integral_const_mul]

theorem cosine_sub (hf : Integrable f) (hg : Integrable g) : cosine (fun u => f u - g u) ξ = cosine f ξ - cosine g ξ := by
  simp only [cosine, mul_sub, integral_sub (integrable_cos_mul ξ hf) (integrable_cos_mul ξ hg)]

theorem cosine_convolution (hf : Integrable f) (hg : Integrable g) (even : ∀ u, g (-u) = g u) :
    cosine (f ⋆ g) ξ = cosine f ξ * cosine g ξ := by
  simp only [cosine, convolution_lsmul, smul_eq_mul]
  rw [← integral_mul_const]
  conv_lhs => simp only [← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1 with t
    rw [← integral_add_right_eq_self _ t]
    calc _ = ∫ u, cos (ξ t) * f t * (cos (ξ u) * g u) - sin (ξ t) * f t * (sin (ξ u) * g u) := by
          congr 1 with u; simp only [map_add, cos_add, add_sub_cancel_right]; ring
      _ = _ := by
          rw [integral_sub ((integrable_cos_mul ξ hg).const_mul _) ((integrable_sin_mul ξ hg).const_mul _), integral_const_mul,
            integral_const_mul, integral_sin_mul ξ even, mul_zero, sub_zero]
  · exact (hf.convolution_integrand (.lsmul ℝ ℝ) hg).bdd_mul (c := 1) (f := fun p : E × E => cos (ξ p.1))
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => abs_cos_le_one _)

open FourierTransform in
theorem fourier_eq_cosine (hf : Integrable f) (even : ∀ u, f (-u) = f u) (η : E) :
    𝓕 (fun u => (f u : ℂ)) η = cosine f ((-2 * π) • innerSL ℝ η) := by
  set ξ := (-2 * π) • innerSL ℝ η
  calc _ = ∫ u, ((cos (ξ u) * f u : ℝ) : ℂ) + (sin (ξ u) * f u : ℝ) * Complex.I := by
        rw [fourier_eq']
        congr 1 with u
        rw [show -2 * π * inner ℝ u η = ξ u by simp [ξ, real_inner_comm], Complex.exp_mul_I]
        push_cast [smul_eq_mul]
        ring
    _ = _ := by
        rw [integral_add (integrable_cos_mul ξ hf).ofReal ((integrable_sin_mul ξ hf).ofReal.mul_const _), integral_mul_const,
          integral_complex_ofReal, integral_complex_ofReal, integral_sin_mul ξ even]
        simp [cosine]

end

structure IsBump (w : ℝ) (f : 𝓢(E, ℝ)) : Prop where
  nonneg (u) : 0 ≤ f u
  le_one (u) : f u ≤ 1
  zero : f 0 = 1
  even (u) : f (-u) = f u
  support {u} : w ≤ ‖u‖ → f u = 0
  definite (ξ) : 0 ≤ cosine f ξ

variable {f g : 𝓢(E, ℝ)}

theorem IsBump.pos (h : IsBump w f) : 0 < w := not_le.1 fun l => one_ne_zero (h.zero ▸ h.support (by simpa))

theorem IsBump.integral_pos (h : IsBump w f) : 0 < ∫ u, f u :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) f.continuous f.integrable h.nonneg (by simp [h.zero])

theorem IsBump.subst {w' : ℝ} (h : IsBump w f) (A : E ≃L[ℝ] E) (hA : ∀ u, w' ≤ ‖u‖ → w ≤ ‖A u‖) : IsBump w' (subst A f) := by
  refine ⟨fun _ => h.nonneg _, fun _ => h.le_one _, by simp [h.zero], by simp [h.even], fun l => h.support (hA _ l), fun ξ => ?_⟩
  have e := integral_map_equiv (μ := volume) A.toHomeomorph.toMeasurableEquiv fun u => cos (ξ (A.symm u)) * f u
  have m := Measure.map_linearMap_addHaar_eq_smul_addHaar volume A.toLinearEquiv.isUnit_det'.ne_zero
  rw [show ⇑A.toHomeomorph.toMeasurableEquiv = ⇑A.toLinearEquiv.toLinearMap from rfl, m, integral_smul_measure] at e
  refine le_of_le_of_eq (smul_nonneg ENNReal.toReal_nonneg (h.definite (ξ.comp A.symm.toContinuousLinearMap))) (e.trans ?_)
  simp [cosine]

theorem IsBump.stretch (h : IsBump 1 f) (hw : 0 < w) : IsBump w (stretch w f) := by
  rw [Entry.stretch, dite_eq_right hw.ne']
  refine h.subst _ fun u l => ?_
  change 1 ≤ ‖w⁻¹ • u‖
  rwa [norm_smul, norm_of_nonneg (inv_pos.2 hw).le, one_le_inv_mul₀ hw]

theorem exists_convolution {a b : ℝ} (hf : ∀ u, a ≤ ‖u‖ → f u = 0) (hg : ∀ u, b ≤ ‖u‖ → g u = 0) :
    ∃ k : 𝓢(E, ℝ), ⇑k = ⇑f ⋆ ⇑g ∧ ∀ u, a + b ≤ ‖u‖ → k u = 0 := by
  have c {f : E → ℝ} {a} (hf : ∀ u, a ≤ ‖u‖ → f u = 0) : HasCompactSupport f :=
    .intro (isCompact_closedBall 0 a) fun u h => hf u (by simp at h; exact h.le)
  refine ⟨((c hf).convolution _ (c hg)).toSchwartzMap
    ((c hg).contDiff_convolution_right (n := ⊤) (.lsmul ℝ ℝ) (f.continuous.locallyIntegrable (μ := volume)) (g.smooth ⊤)), rfl, fun u l => ?_⟩
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  rcases le_total a ‖t‖ with h | h
  · simp [hf t h]
  · simp [hg (u - t) (by linarith [norm_sub_norm_le u t])]

variable (E) in
theorem exists_bump : ∃ f : 𝓢(E, ℝ), IsBump 1 f := by
  let b : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let a : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have even (u) : a (-u) = a u := b.neg u
  have s (u) (h : 1 / 2 ≤ ‖u‖) : a u = 0 := b.zero_of_le_dist (by rwa [dist_zero_right])
  have i : Integrable fun t => a t * a t := (b.continuous.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  obtain ⟨k, e, hk⟩ := exists_convolution s s
  have e' (u) : k u = ∫ t, a t * a (u - t) := congrFun e u
  have e0 : k 0 = ∫ t, a t * a t := by simp [e', even]
  have pos : 0 < k 0 := e0 ▸ integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) i (fun _ => mul_self_nonneg _)
    (by simp [show a 0 = 1 from b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)])
  refine ⟨(k 0)⁻¹ • k, fun u => mul_nonneg (by positivity) ((e' u).ge.trans' (integral_nonneg fun t => mul_nonneg b.nonneg b.nonneg)),
    fun u => (inv_mul_le_one₀ pos).2 ?_, inv_mul_cancel₀ pos.ne', fun u => congrArg ((k 0)⁻¹ * ·) ?_,
    fun {u} l => mul_eq_zero_of_right _ (hk u (by linarith)), fun ξ => ?_⟩
  · calc k u ≤ ∫ t, (a t * a t + a (u - t) * a (u - t)) / 2 := (e' u).le.trans <|
          integral_mono_of_nonneg (.of_forall fun t => mul_nonneg b.nonneg b.nonneg) ((i.add (i.comp_sub_left u)).div_const 2)
            (.of_forall fun t => by nlinarith [sq_nonneg (a t - a (u - t))])
      _ = _ := by rw [integral_div, integral_add i (i.comp_sub_left u), integral_sub_left_eq_self fun t => a t * a t, e0]; ring
  · change k (-u) = k u
    rw [e', e', ← integral_neg_eq_self]
    simp only [even, ← neg_sub']
  · change 0 ≤ cosine (fun u => (k 0)⁻¹ * k u) ξ
    rw [cosine_mul]
    refine mul_nonneg (by positivity) ?_
    rw [e, cosine_convolution ξ a.integrable a.integrable even]
    exact mul_self_nonneg _

variable (E) in
def round (w : ℝ) : 𝓢(E, ℝ) := stretch w (exists_bump E).choose

theorem isBump_round (hw : 0 < w) : IsBump w (round E w) := (exists_bump E).choose_spec.stretch hw

theorem round_apply (hw : w ≠ 0) (u) : round E w u = round E 1 (w⁻¹ • u) := by simp [round, stretch_apply, hw]

variable (E) in
theorem exists_excess : ∃ k : 𝓢(E, ℝ), (∀ u, k (-u) = k u) ∧ (∀ u, 3 ≤ ‖u‖ → k u = 0) ∧ ∫ u, k u = 0 ∧ 0 ≤ k 0 ∧ (∀ u, |k u| ≤ 1) ∧
    ∀ ξ, 0 ≤ cosine k ξ ∧ cosine (round E 1) ξ - (2 ^ Module.finrank ℝ E)⁻¹ * cosine (round E 2) ξ ≤ cosine k ξ := by
  have h1 := isBump_round (E := E) one_pos
  have h2 := isBump_round (E := E) two_pos
  obtain ⟨k, e, hk⟩ := exists_convolution (fun _ => h2.support) fun _ => h1.support
  have e' (u) : k u = ∫ t, round E 2 t * round E 1 (u - t) := congrFun e u
  have p1 := h1.integral_pos
  have p2 := h2.integral_pos
  have i : ∫ u, round E 2 u = 2 ^ Module.finrank ℝ E * ∫ u, round E 1 u := by
    simp only [round_apply two_ne_zero]
    exact Measure.integral_comp_inv_smul_of_nonneg _ _ zero_le_two
  have c (ξ) : cosine (round E 1 - (∫ u, round E 2 u)⁻¹ • k : 𝓢(E, ℝ)) ξ = cosine (round E 1) ξ * (1 - cosine (round E 2) ξ / ∫ u, round E 2 u) := by
    change cosine (fun u => round E 1 u - (∫ u, round E 2 u)⁻¹ * k u) ξ = _
    rw [cosine_sub ξ (round E 1).integrable (k.integrable.const_mul _), cosine_mul, e,
      cosine_convolution ξ (round E 2).integrable (round E 1).integrable h1.even]
    ring
  have pos (u) : 0 ≤ (∫ u, round E 2 u)⁻¹ * k u :=
    mul_nonneg (by positivity) ((integral_nonneg fun t => mul_nonneg (h2.nonneg _) (h1.nonneg _)).trans (e' u).ge)
  have le (u) : (∫ u, round E 2 u)⁻¹ * k u ≤ 1 := (inv_mul_le_one₀ p2).2 <| (e' u).le.trans <|
    integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (h2.nonneg _) (h1.nonneg _)) (round E 2).integrable
      (.of_forall fun t => mul_le_of_le_one_right (h2.nonneg _) (h1.le_one _))
  refine ⟨round E 1 - (∫ u, round E 2 u)⁻¹ • k, fun u => ?_, fun u l => ?_, ?_, sub_nonneg.2 ((le 0).trans h1.zero.ge),
    fun u => abs_sub_le_of_nonneg_of_le (h1.nonneg u) (h1.le_one u) (pos u) (le u), fun ξ => ?_⟩
  · have : k (-u) = k u := by rw [e', e', ← integral_neg_eq_self]; simp only [h1.even, h2.even, ← neg_sub']
    simp [h1.even, this]
  · simp [h1.support (u := u) (by linarith), hk u (by linarith)]
  · simpa [cosine, p2.ne'] using c 0
  · rw [c]
    refine ⟨mul_nonneg (h1.definite ξ) (sub_nonneg.2 ((div_le_one p2).2 (cosine_le ξ (round E 2).integrable h2.nonneg))), ?_⟩
    rw [mul_sub, mul_one]
    refine sub_le_sub_left ((mul_le_mul_of_nonneg_right (cosine_le ξ (round E 1).integrable h1.nonneg)
      (div_nonneg (h2.definite ξ) p2.le)).trans_eq ?_) _
    rw [i]
    field_simp

end Grand.Entry
