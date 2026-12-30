import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.OneParameterSubgroups
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

theorem abs_le_of_uIcc {s x : ℝ} (hs : s ∈ Set.uIcc 0 x) : |s| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [Set.uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
  · rw [Set.uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]

theorem kf {H : ComplexGLProduct W r → ℂ} (hH : C1 H) (z : ComplexGLProduct W r) (l : List (W × I0 r)) :
    HasFDerivAt (fun τ => H (z * OneParameterProduct₃ l τ))
      ((l.map fun b => (ContinuousLinearMap.proj b : (W × I0 r → ℝ) →L[ℝ] ℝ).smulRight (dr b H z)).sum) 0 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have : (fun τ : W × I0 r → ℝ => H (z * OneParameterProduct₃ [] τ)) = fun _ => H z := by funext τ; simp [OneParameterProduct₃]
    rw [this]; exact hasFDerivAt_const _ _
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    set D := dr b H z with hD
    have hB : HasFDerivAt (fun τ : W × I0 r → ℝ => H (z * OneParameterProduct₃ l τ * Q b (τ b)) - H (z * OneParameterProduct₃ l τ))
        ((ContinuousLinearMap.proj b : (W × I0 r → ℝ) →L[ℝ] ℝ).smulRight D) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hF : Continuous (fun p : (W × I0 r → ℝ) × ℝ => dr b H (z * OneParameterProduct₃ l p.1 * Q b p.2)) :=
        (hH.2 b).comp ((continuous_const.mul ((continuous_oneParameterProduct l).comp continuous_fst)).mul ((Q_cont b).comp continuous_snd))
      have h0 : (fun p : (W × I0 r → ℝ) × ℝ => dr b H (z * OneParameterProduct₃ l p.1 * Q b p.2)) (0, 0) = D := by
        simp [oneParameterProduct_zero, Q_zero, D]
      have hF' := hF.continuousAt (x := ((0 : W × I0 r → ℝ), (0 : ℝ)))
      have h0' : dr b H (z * OneParameterProduct₃ l ((0 : W × I0 r → ℝ), (0:ℝ)).1 * Q b ((0 : W × I0 r → ℝ), (0:ℝ)).2) = D := h0
      rw [ContinuousAt, h0'] at hF'
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hF'.eventually (Metric.ball_mem_nhds D hc))
      filter_upwards [Metric.ball_mem_nhds (0 : W × I0 r → ℝ) hδ] with τ hτ
      simp only [zero_add, oneParameterProduct_zero, mul_one, Pi.zero_apply, Q_zero, sub_self, sub_zero,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Complex.real_smul]
      have hτ' : ‖τ‖ < δ := by simpa using hτ
      have key := mv hH b (z * OneParameterProduct₃ l τ) (τ b) D c (fun s hs => by
        have hs' : |s| ≤ |τ b| := abs_le_of_uIcc hs
        have htb : |τ b| ≤ ‖τ‖ := by simpa using norm_le_pi_norm τ b
        have := hδ' (y := (τ, s)) (by
          rw [Prod.dist_eq]; simp only [dist_zero_right, Real.norm_eq_abs]
          exact max_lt hτ' (lt_of_le_of_lt (hs'.trans htb) hτ'))
        exact (le_of_lt (by simpa [dist_eq_norm] using this)))
      calc _ ≤ c * |τ b| := key
        _ ≤ c * ‖τ‖ := mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm τ b) hc.le
    have h2 : HasFDerivAt (fun τ => H (z * OneParameterProduct₃ (b :: l) τ)) _ 0 :=
      (ih.add hB).congr_of_eventuallyEq (Eventually.of_forall fun τ => by
        simp only [OneParameterProduct₃, List.foldr_cons, mul_assoc, Pi.add_apply]
        ring)
    rwa [add_comm] at h2

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
