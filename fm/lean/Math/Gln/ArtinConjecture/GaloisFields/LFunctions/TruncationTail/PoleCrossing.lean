import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.KernelNumerator
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base}

theorem one_mem_lengthFiltration (W : TowerWithFamilies B) (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
  refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
  funext g; simp [mono]

def VerticalLineIntegrand (Y : ℝ) (b Θ : B.P → ℂ) (H : ℂ → ℂ) (w : ℂ) : ℂ := (Y : ℂ) ^ w * KernelEntireNumerator w * D (sh b w) Θ * H w

theorem tendsto_inv_sq : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => 1 + ‖t‖ ^ 2) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  have := tendsto_inv_atTop_zero.comp h1
  refine this.congr fun t => ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem ri {c : Consts} (W : TowerWithFamilies B) (hW : W.A3 c) (hB : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam)
    {Y : ℝ} (hY : 1 ≤ Y) (b Θ : B.P → ℂ) (hbS : ∀ p, pl p ∈ W.S → b p = 0) (M : ℝ)
    (hb1 : ∀ p, ‖sh b 1 p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    {δ x : ℝ} (hδ : 0 < δ) (hδx : δ < x) (hsum : Summable fun p => ‖b p‖ * (nm p : ℝ) ^ x * ‖Θ (bar p)‖)
    (H : ℂ → ℂ) (KH : ℝ) (hHd : DifferentiableOn ℂ H {w | -x < w.re ∧ w.re < 2})
    (hHb : ∀ w : ℂ, -x < w.re → w.re < 2 → ‖H w‖ ≤ KH)
    (hHm : ∀ t : ℝ, H (1 + t * I) = W.placewiseMean i 1 (Θ + sh b (1 + t * I))) :
    W.placewiseMean i (cut (QuadraticExpSeries fun p g => W.x i p g) b Y) Θ - D b Θ * H 0 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, VerticalLineIntegrand Y b Θ H (-δ + t * I) / (-δ + t * I) := by
  have hT := ArtinGalois.MeanValueTheory.basicEstimates_holds
  have hE := ArtinGalois.MeanValueTheory.meanCutExchange_holds hT
  have hVS : ArtinGalois.A6.VShift := hT.2.2.2.1
  have hnm2 : ∀ p : B.P, (2 : ℝ) ≤ nm p := fun p => by
    have := ((hT.1.1 B.toPlaces hB).1 p).2.2.2; exact_mod_cast this
  have hnm : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by linarith [hnm2 p]
  have hY0 : (0 : ℝ) < Y := by linarith
  have hx0 : 0 < x := by linarith
  have hsum1 : Summable fun p => ‖sh b ((1 : ℝ) : ℂ) p * Θ (bar p)‖ := by
    refine hsum.of_nonneg_of_le (fun p => norm_nonneg _) fun p => ?_
    rw [norm_mul, sh_norm _ _ _ (hnm p)]
    have : (nm p : ℝ) ^ (-((1 : ℝ) : ℂ).re) ≤ (nm p : ℝ) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (hnm p) (by simp; linarith)
    have h1 := norm_nonneg (b p); have h2 := norm_nonneg (Θ (bar p))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h1) h2
  have e1 := hE B c W hW hB i M 1 Y 1 b Θ one_pos hY0 le_rfl hbS (by simpa using hb1) hΘ hsum1 1 (one_mem_lengthFiltration W i)
  rw [one_mul] at e1
  set U : Set ℂ := {w | -x < w.re ∧ w.re < 2} with hUdef
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  set S := ∑' p, ‖b p‖ * (nm p : ℝ) ^ x * ‖Θ (bar p)‖ with hSdef
  obtain ⟨hDd, hDb⟩ := D_gen (B := B) hUo (fun w => sh b w) (fun _ => Θ)
    (fun p => by
      simp only [sh]
      exact ((differentiableOn_const _).mul (fun w _ => (differentiableAt_neg_iff.2 differentiableAt_id).const_cpow
        (Or.inl (by have := hnm p; norm_cast; intro h; rw [h] at this; norm_num at this)) |>.differentiableWithinAt)).mul
        (differentiableOn_const _))
    (fun p => ‖b p‖ * (nm p : ℝ) ^ x * ‖Θ (bar p)‖) hsum
    (fun p w hw => by
      rw [sh_norm _ _ _ (hnm p)]
      have : (nm p : ℝ) ^ (-w.re) ≤ (nm p : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (hnm p) (by linarith [hw.1])
      have h1 := norm_nonneg (b p); have h2 := norm_nonneg (Θ (bar p))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h1) h2)
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
  have hcp : DifferentiableOn ℂ (fun w : ℂ => (Y : ℂ) ^ w) U := fun w _ =>
    (DifferentiableAt.const_cpow (f := fun w : ℂ => w) differentiableAt_id (Or.inl hYc)).differentiableWithinAt
  have hFd : DifferentiableOn ℂ (VerticalLineIntegrand Y b Θ H) U := by
    show DifferentiableOn ℂ (fun w => (Y : ℂ) ^ w * KernelEntireNumerator w * D (sh b w) Θ * H w) U
    exact ((hcp.mul differentiable_Gk.differentiableOn).mul hDd).mul hHd
  obtain ⟨KG, hKG0, hKG⟩ := exists_norm_Gk_le_on_strip (x + 2)
  have hKH : 0 ≤ KH := (norm_nonneg _).trans (hHb 0 (by simp; linarith) (by simp))
  have hFb : ∀ w ∈ U, w.re ≤ 1 → ‖VerticalLineIntegrand Y b Θ H w‖ ≤ Y * KG * Real.exp S * KH * (1 + w.im ^ 2)⁻¹ := by
    intro w hw hw1
    unfold VerticalLineIntegrand
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY0]
    have h1 : Y ^ w.re ≤ Y := by
      calc Y ^ w.re ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY hw1
        _ = Y := Real.rpow_one Y
    have h2 := hKG w (by rw [abs_le]; constructor <;> linarith [hw.1, hw.2])
    have h3 := hDb w hw
    have h4 := hHb w hw.1 hw.2
    have : 0 ≤ (1 + w.im ^ 2)⁻¹ := by positivity
    calc Y ^ w.re * ‖KernelEntireNumerator w‖ * ‖D (sh b w) Θ‖ * ‖H w‖ ≤ Y * (KG * (1 + w.im ^ 2)⁻¹) * Real.exp S * KH := by
          gcongr
      _ = _ := by ring
  set wf : ℝ → ℝ := fun t => Y * KG * Real.exp S * KH * max 1 (1 / δ) * (1 + t ^ 2)⁻¹ with hwf
  have hvs := hVS (VerticalLineIntegrand Y b Θ H) (-δ) 1 0 (VerticalLineIntegrand Y b Θ H 0) wf (by simp; linarith) (by simp)
    (fun z hz => hFd.analyticAt (hUo.mem_nhds ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    (integrable_inv_one_add_sq.const_mul _)
    (by
      have := tendsto_inv_sq.const_mul (Y * KG * Real.exp S * KH * max 1 (1 / δ))
      simpa [hwf] using this)
    (fun z hz1 hz2 hz3 => by
      have hzU : z ∈ U := ⟨by linarith, by linarith⟩
      rw [sub_zero, norm_div]
      have hz0 : 0 < ‖z‖ ∧ 1 / ‖z‖ ≤ max 1 (1 / δ) := by
        simp only [zero_im, sub_zero] at hz3
        rcases hz3 with h | h | h
        · have : 1 ≤ ‖z‖ := h.trans (Complex.abs_im_le_norm z)
          refine ⟨by linarith, (div_le_one (by linarith)).2 this |>.trans (le_max_left _ _)⟩
        · have : δ ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z; rw [h, abs_neg, abs_of_pos hδ] at this; exact this
          refine ⟨by linarith, (one_div_le_one_div_of_le hδ this).trans (le_max_right _ _)⟩
        · have : 1 ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z; rw [h, abs_one] at this; exact this
          refine ⟨by linarith, (div_le_one (by linarith)).2 this |>.trans (le_max_left _ _)⟩
      have hb := hFb z hzU hz2
      rw [div_eq_mul_one_div]
      have h0 : 0 ≤ Y * KG * Real.exp S * KH * (1 + z.im ^ 2)⁻¹ := by positivity
      calc ‖VerticalLineIntegrand Y b Θ H z‖ * (1 / ‖z‖) ≤ (Y * KG * Real.exp S * KH * (1 + z.im ^ 2)⁻¹) * max 1 (1 / δ) := by
            gcongr
            exact hz0.2
        _ = wf z.im := by simp only [hwf]; ring)
    rfl
  simp only [ofReal_one, ofReal_neg, sub_zero] at e1 hvs
  have hint : ∀ t : ℝ, (Y : ℂ) ^ ((1 : ℂ) + t * I) * kk ((1 : ℂ) + t * I) *
      D (sh b ((1 : ℂ) + t * I)) Θ * W.placewiseMean i 1 (Θ + sh b ((1 : ℂ) + t * I)) =
      VerticalLineIntegrand Y b Θ H ((1 : ℂ) + t * I) / ((1 : ℂ) + t * I) := by
    intro t
    rw [kk_eq_Gk_div (by simp), ← hHm t, VerticalLineIntegrand]
    ring
  simp_rw [hint] at e1
  rw [e1, hvs]
  have hF0 : VerticalLineIntegrand Y b Θ H 0 = D b Θ * H 0 := by
    simp [VerticalLineIntegrand, Gk_zero_eq_one, sh_zero]
  rw [hF0]
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  ring

end ArtinGaloisProofs.MeanTailBound
