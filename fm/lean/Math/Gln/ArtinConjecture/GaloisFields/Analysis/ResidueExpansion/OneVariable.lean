import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.RectangleResidue
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.MultivariateResidueExpansion

theorem one_add_abs_rpow_neg_two_le (t : ℝ) : (1 + |t|) ^ (-2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have h2 : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [h2]
  apply inv_anti₀ h1
  nlinarith [abs_nonneg t, sq_abs t]

theorem tendsto_one_add_abs_rpow_neg_two_cocompact : Tendsto (fun T : ℝ => (1 + |T|) ^ (-2 : ℝ)) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => 1 + |T|) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_norm_cocompact_atTop (E := ℝ)).congr fun x => Real.norm_eq_abs x)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp h

theorem shift1 {G : ℂ → ℂ} {κ' κ B : ℝ} {Z : Finset ℂ} (hk : κ' ≤ κ)
    (hG : AnalyticOnNhd ℂ G {z | κ' ≤ z.re ∧ z.re ≤ κ}) (hZ : ∀ w ∈ Z, κ' < w.re ∧ w.re < κ)
    (hB : ∀ z : ℂ, κ' ≤ z.re → z.re ≤ κ → ‖G z‖ ≤ B * (1 + |z.im|) ^ (-2 : ℝ)) :
    ∫ t : ℝ, G (κ + t * I) / ∏ w ∈ Z, ((κ : ℂ) + t * I - w) =
      (∫ t : ℝ, G (κ' + t * I) / ∏ w ∈ Z, ((κ' : ℂ) + t * I - w)) +
        2 * Real.pi * ∑ w ∈ Z, G w / ∏ w' ∈ Z.erase w, (w - w') := by
  set F : ℂ → ℂ := fun z => G z / ∏ w ∈ Z, (z - w) with hF
  show ∫ t : ℝ, F (κ + t * I) = (∫ t : ℝ, F (κ' + t * I)) + _
  have hB0 : 0 ≤ B := by
    have h := hB κ (by simp [hk]) (by simp)
    have hp : 0 < (1 + |((κ : ℂ)).im|) ^ (-2 : ℝ) := by positivity
    by_contra hneg
    have hneg := not_le.1 hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hp, norm_nonneg (G κ)]
  have hcont : ContinuousOn G {z | κ' ≤ z.re ∧ z.re ≤ κ} := hG.continuousOn
  have lineI : ∀ c : ℝ, κ' ≤ c → c ≤ κ → (∀ w ∈ Z, c ≠ w.re) →
      Integrable (fun t : ℝ => F (c + t * I)) := by
    intro c h1 h2 hne
    have hpos : ∀ w ∈ Z, 0 < |c - w.re| := fun w hw => abs_pos.2 (sub_ne_zero.2 (hne w hw))
    set C := ∏ w ∈ Z, |c - w.re|⁻¹ with hCdef
    have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => by positivity
    refine ((integrable_inv_one_add_sq).const_mul (B * C)).mono' ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.div (hcont.comp_continuous (by fun_prop) fun t => by simp [h1, h2])
        (by fun_prop) fun t => ?_
      rw [Finset.prod_ne_zero_iff]
      intro w hw e
      have := congrArg Complex.re e
      simp at this
      exact hne w hw (by linarith)
    · have hz : ‖(∏ w ∈ Z, ((c : ℂ) + t * I - w))⁻¹‖ ≤ C := by
        rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
        refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w hw => ?_
        refine inv_anti₀ (hpos w hw) ?_
        have := Complex.abs_re_le_norm ((c : ℂ) + t * I - w)
        simpa using this
      have hg := hB (c + t * I) (by simp [h1]) (by simp [h2])
      have him : ((c : ℂ) + t * I).im = t := by simp
      rw [him] at hg
      have e : F (c + t * I) = G (c + t * I) * (∏ w ∈ Z, ((c : ℂ) + t * I - w))⁻¹ := by
        rw [hF]; dsimp only; rw [div_eq_mul_inv]
      rw [e, norm_mul]
      have := one_add_abs_rpow_neg_two_le t
      calc ‖G (c + t * I)‖ * ‖(∏ w ∈ Z, ((c : ℂ) + t * I - w))⁻¹‖
          ≤ (B * (1 + |t|) ^ (-2 : ℝ)) * C := mul_le_mul hg hz (norm_nonneg _) (by positivity)
        _ ≤ B * C * (1 + t ^ 2)⁻¹ := by nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hB0 hC)]
  set T₀ := ∑ w ∈ Z, |w.im| with hT₀
  have hT0 : 0 ≤ T₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwT : ∀ w ∈ Z, |w.im| ≤ T₀ := fun w hw =>
    Finset.single_le_sum (f := fun w : ℂ => |w.im|) (fun _ _ => abs_nonneg _) hw
  have horiz : ∀ {l : Filter ℝ}, l ≤ cocompact ℝ →
      Tendsto (fun T : ℝ => ∫ x in κ'..κ, F (x + T * I)) l (𝓝 0) := by
    intro l hl
    refine squeeze_zero_norm' (a := fun T => B * (1 + |T|) ^ (-2 : ℝ) * |κ - κ'|) ?_ ?_
    · have hev : ∀ᶠ T in cocompact ℝ, T₀ + 1 ≤ |T| := by
        simpa using (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (T₀ + 1)
      filter_upwards [hl hev] with T hT
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hk] at hx
      have h1 : ((x : ℂ) + T * I).re = x := by simp
      have h2 : ((x : ℂ) + T * I).im = T := by simp
      have hd : 1 ≤ ‖∏ w ∈ Z, ((x : ℂ) + T * I - w)‖ := by
        rw [norm_prod]
        calc (1 : ℝ) = ∏ w ∈ Z, (1 : ℝ) := by simp
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w hw => by
            have h3 := Complex.abs_im_le_norm ((x : ℂ) + T * I - w)
            have e : ((x : ℂ) + T * I - w).im = T - w.im := by simp
            rw [e] at h3
            have h4 := hwT w hw
            have h5 := abs_sub_abs_le_abs_sub T w.im
            linarith
      have hg := hB (x + T * I) (by rw [h1]; exact hx.1.le) (by rw [h1]; exact hx.2)
      rw [h2] at hg
      have e : F (x + T * I) = G (x + T * I) / ∏ w ∈ Z, ((x : ℂ) + T * I - w) := by rw [hF]
      rw [e, norm_div]
      calc ‖G (x + T * I)‖ / ‖∏ w ∈ Z, ((x : ℂ) + T * I - w)‖ ≤ ‖G (x + T * I)‖ :=
            div_le_self (norm_nonneg _) hd
        _ ≤ _ := hg
    · have := ((tendsto_one_add_abs_rpow_neg_two_cocompact.mono_left hl).const_mul B).mul_const |κ - κ'|
      simpa using this
  have ia := lineI κ hk le_rfl (fun w hw => (hZ w hw).2.ne')
  have ib := lineI κ' le_rfl hk (fun w hw => (hZ w hw).1.ne)
  have l1 := intervalIntegral_tendsto_integral ia tendsto_neg_atTop_atBot tendsto_id
  have l2 := intervalIntegral_tendsto_integral ib tendsto_neg_atTop_atBot tendsto_id
  have l3 := (horiz (l := atBot) atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have l4 := horiz (l := atTop) atTop_le_cocompact
  have lim := (((l1.const_mul I).sub (l2.const_mul I)).add l3).sub l4
  have ev : ∀ᶠ T : ℝ in atTop, ArtinGaloisProofs.A6Shift.bd F κ' κ (-T) T =
      2 * Real.pi * I * ∑ w ∈ Z, G w / ∏ w' ∈ Z.erase w, (w - w') := by
    filter_upwards [eventually_gt_atTop T₀] with T hT
    exact ArtinGaloisProofs.A6Shift.rectRes hk (by linarith) (hG.mono fun z hz => ⟨hz.1, hz.2.1⟩)
      (fun w hw => by
        obtain ⟨h1, h2⟩ := abs_lt.1 (lt_of_le_of_lt (hwT w hw) hT)
        exact ⟨(hZ w hw).1, (hZ w hw).2, h1, h2⟩)
  have huniq := tendsto_nhds_unique (lim.congr' (Eventually.of_forall fun T => rfl))
    ((tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * I * ∑ w ∈ Z, G w / ∏ w' ∈ Z.erase w, (w - w'))).congr'
      (ev.mono fun T h => h.symm))
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination huniq

end ArtinGaloisProofs.MultivariateResidueExpansion
