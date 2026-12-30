import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedKernels

open Complex Filter Topology

namespace GeneralLinearForms.Proofs₂.RankKernelStep
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem pn {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∃ s, F s ≠ 0) (u : ℂ) : ∀ᶠ s in 𝓝[≠] u, F s ≠ 0 := by
  refine (hF.analyticAt u).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
  obtain ⟨s, hs⟩ := h
  have := (show AnalyticOnNhd ℂ F Set.univ from fun s _ => hF.analyticAt s).eq_of_eventuallyEq (g := fun _ => 0) (fun s _ => analyticAt_const) (z₀ := u) he
  exact hs (by rw [this])

theorem both {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h : ∃ s, F s ≠ 0) (h' : ∃ s, G s ≠ 0) : ∃ s, F s * G s ≠ 0 := by
  obtain ⟨s, h1, h2⟩ := ((pn hF h 0).and (pn hG h' 0)).exists
  exact ⟨s, mul_ne_zero h1 h2⟩

theorem invLeftGamma_ne_zero_of_re_pos (𝕜 : Type) [RCLike 𝕜] (j : ℤ) (w : ℂ) (hw : 0 < w.re) : iL 𝕜 (j, w) ≠ 0 := by
  unfold iL
  split_ifs
  · refine inv_ne_zero (Gammaℝ_ne_zero_of_re_pos ?_)
    simp only [add_re, natCast_re]
    have : (0 : ℝ) ≤ (wt 𝕜 j : ℝ) := Nat.cast_nonneg _
    linarith
  · refine inv_ne_zero ?_
    rw [Gammaℂ_def]
    have hre : 0 < (w + (wt 𝕜 j : ℂ) / 2).re := by
      have e : ((wt 𝕜 j : ℂ) / 2).re = (wt 𝕜 j : ℝ) / 2 := by
        rw [show ((wt 𝕜 j : ℂ) / 2) = (((wt 𝕜 j : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      rw [add_re, e]
      have : (0 : ℝ) ≤ (wt 𝕜 j : ℝ) := Nat.cast_nonneg _
      linarith
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hre)
    rw [Ne, cpow_eq_zero_iff]
    intro h
    have : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    exact this h.1

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → GeneralLinearForms.ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → GeneralLinearForms.ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → GeneralLinearForms.ArchimedeanWhittakerIntegrals.KernelMellinTransforms → GeneralLinearForms.ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → GeneralLinearForms.ArchimedeanWhittakerIntegrals.MellinEntireBoundedInStrips → ConvolvedKernelMellinTransforms := by
  intro chh kd cv mel eb Mb 𝕜 _ _ _ μ κ x hμ hκ hκ0
  obtain ⟨_, _, _, _, hadd, _, _, hKD⟩ := chh 𝕜
  obtain ⟨c, hc, hmel⟩ := mel 𝕜 μ hμ.1
  have hwt : wt 𝕜 (x.1 - x.1) = 0 := by simp [wt]
  have dκ : Differentiable ℂ fun s : ℂ => UnitsMellinTransform μ κ (0, s) := (Mb 𝕜 μ hμ.1 κ hκ 0).1
  have hsh : ∀ (k₁ : 𝕜ˣ → ℂ) (s : ℂ), UnitsMellinTransform μ (fun t => k₁ t / ch x t) (0, s) = UnitsMellinTransform μ k₁ (x.1, x.2 + s) := by
    intro k₁ s
    unfold UnitsMellinTransform
    congr 1
    funext t
    have : ch ((x.1, x.2 + s) : CharacterEntry) t = ch x t * ch (0, s) t := by
      rw [← hadd]; congr 1; ext <;> simp
    rw [this, div_div]
  have gen : ∀ (k₁ : 𝕜ˣ → ℂ) (E : ℂ → ℂ), IsRapidDecayAtZeroAndInfinity k₁ → Differentiable ℂ E → (∃ s, E s ≠ 0) → (∀ s, UnitsMellinTransform μ k₁ (x.1, s) = c * E s) →
      IsRapidDecayAtZeroAndInfinity (cvU μ κ fun t => k₁ t / ch x t) ∧ ∃ s, UnitsMellinTransform μ (cvU μ κ fun t => k₁ t / ch x t) (0, s) ≠ 0 := by
    intro k₁ E hk hE hE0 hm
    have hk' : IsRapidDecayAtZeroAndInfinity fun t => k₁ t / ch x t := ((hKD k₁ hk).2.1 x)
    obtain ⟨_, h2, _, h4, _⟩ := cv 𝕜 μ hμ.1 κ _ hκ hk'
    refine ⟨h2, ?_⟩
    have hE' : Differentiable ℂ fun s : ℂ => c * E (x.2 + s) := (hE.comp (differentiable_id.const_add x.2)).const_mul c
    obtain ⟨s₀, hs₀⟩ := hE0
    obtain ⟨s, hs⟩ := both dκ hE' hκ0 ⟨s₀ - x.2, by simpa using mul_ne_zero hc hs₀⟩
    exact ⟨s, by rw [h4, hsh, hm]; exact hs⟩
  have hkd := kd 𝕜 x.1
  have heb := eb 𝕜 {((x.1, 0) : CharacterEntry)}
  refine ⟨gen (rightFactorKernel x.1) (GaussianGammaProductRight 𝕜 {(x.1, 0)}) hkd.2.1 heb.2.1 ⟨0, ?_⟩ fun s => by rw [(hmel x.1 x.1 s).2, if_pos hwt],
    gen (leftFactorKernel x.1) (GaussianGammaProductLeft 𝕜 {(x.1, 0)}) hkd.1 heb.1 ⟨1, ?_⟩ fun s => by rw [(hmel x.1 x.1 s).1, if_pos hwt]⟩
  · simp only [GaussianGammaProductRight, Multiset.map_singleton, Multiset.prod_singleton, iR]
    refine mul_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero _ I_ne_zero) (invLeftGamma_ne_zero_of_re_pos 𝕜 _ _ (by simp)))
  · simp only [GaussianGammaProductLeft, Multiset.map_singleton, Multiset.prod_singleton]
    exact mul_ne_zero (exp_ne_zero _) (invLeftGamma_ne_zero_of_re_pos 𝕜 _ _ (by simp))

end GeneralLinearForms.Proofs₂.RankKernelStep
