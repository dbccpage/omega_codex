import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.WeightMonotonicity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RealWhittakerCutoff
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.MellinEntireBoundedInStrips → ArchimedeanWhittakerIntegrals.St_Mc → ConvolvedWhittakerFunctionalEquation → ConvolvedWhittakerMellinTransform → ConvolvedWhittakerKernelExists → ArchimedeanModels.St_cut := by
  intro _ hMb hMc hA hB hC 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hSD hl hS hH s₁ ρ
  obtain ⟨v, hv, hCv⟩ := hC 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hSD hl hS
  obtain ⟨r₀, hAv⟩ := hA 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hSD hl hS v hv
  obtain ⟨σ₁, hBσ⟩ := hB 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR σ₀ H hSD hl hS hH
  obtain ⟨r₁, hB1⟩ := hBσ (max ρ (|σ₁| + 1))
  obtain ⟨κ, Bh, hκm, hκi, hBd, hBn, hCi, hCe⟩ := hCv (max r₀ r₁) s₁
  set ρ' := max ρ (|σ₁| + 1) with hρ'
  have hsub : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 ρ' := Metric.ball_subset_ball (le_max_left _ _)
  let e : GL (Fin (1 + l)) 𝕜 → 𝒱 := fun x => ⟨R x v, hS.tr v hv x⟩
  have he1 : (e 1).val = v := by simp [e]
  obtain ⟨hd, hz, hband⟩ := hB1 κ hκm (mono μ κ hκm r₁ _ (le_max_right _ _) hκi) e (fun x => by rw [he1])
  rw [he1] at hband
  have hAa := hAv κ hκm (mono μ κ hκm r₀ _ (le_max_left _ _) hκi)
  refine ⟨fun s => GeneralLinearIntegral μ fun x => H 0 (e x) s * (mp x.val.det z * κ x), Bh, hd.mono hsub, hBd, hBn, fun s₀ hs₀ m h => hz s₀ (hsub hs₀) m h, ?_⟩
  set Hκ : ℂ → ℂ := fun s => GeneralLinearIntegral μ fun x => H 0 (e x) s * (mp x.val.det z * κ x) with hHκ
  set W := cvK μ (TwistedWhittakerCoefficient R ℓ z v) κ with hW
  have eqf : (fun a => ∫ q, L3 W kL a 1 0 q ∂μ.prod (Measure.pi fun _ => μ)) = fun a => ∫ q, R3 W kR a 1 0 q ∂μ.prod (Measure.pi fun _ => μ) :=
    funext fun a => (hAa a).2.2
  have band : ∀ s' : ℂ, σ₁ < s'.re → s' ∈ Metric.ball (0 : ℂ) ρ' →
      Hκ s' * UnitsMellinTransform μ kL (0, s' + (l : ℂ) / 2) = ReciprocalGammaProduct 𝕜 l p p' (0, s') * Bh (s' + (l : ℂ) / 2) * UnitsMellinTransform μ kR (0, s' + (l : ℂ) / 2) := by
    intro s' h1 h2
    have h3 : s'.re < ρ' := lt_of_le_of_lt ((le_abs_self _).trans (abs_re_le_norm s')) (by simpa using h2)
    have hre : (s' + (l : ℂ) / 2).re - (l : ℝ) / 2 = s'.re := by simp
    have hL := left hMc μ hSD.1 W kL hS.kl (s' + (l : ℂ) / 2) (by
      rw [hre]; exact (hband (s'.re : ℂ) (by simpa using h1) (by simpa using h3)).1)
    have hR := right hMc μ hSD.1 W kR hS.kr Bh hCi hCe (s' + (l : ℂ) / 2)
    rw [eqf, hR, add_sub_cancel_right] at hL
    have h4 := (hband s' h1 h3).2 h2
    show Hκ s' * _ = _
    rw [hHκ]; simp only []
    rw [h4, mul_right_comm, ← hL]; ring
  have hML : Differentiable ℂ fun s' : ℂ => UnitsMellinTransform μ kL (0, s' + (l : ℂ) / 2) :=
    (hMb 𝕜 μ hSD.1 kL hS.kl 0).1.comp (differentiable_id.add_const _)
  have hMR : Differentiable ℂ fun s' : ℂ => UnitsMellinTransform μ kR (0, s' + (l : ℂ) / 2) :=
    (hMb 𝕜 μ hSD.1 kR hS.kr 0).1.comp (differentiable_id.add_const _)
  have hf : AnalyticOnNhd ℂ (fun s' => Hκ s' * UnitsMellinTransform μ kL (0, s' + (l : ℂ) / 2)) (Metric.ball 0 ρ') :=
    (hd.mul hML.differentiableOn).analyticOnNhd Metric.isOpen_ball
  have hg : AnalyticOnNhd ℂ (fun s' => ReciprocalGammaProduct 𝕜 l p p' (0, s') * Bh (s' + (l : ℂ) / 2) * UnitsMellinTransform μ kR (0, s' + (l : ℂ) / 2)) (Metric.ball 0 ρ') :=
    ((((differentiable_gammaFactor p p').mul (hBd.comp (differentiable_id.add_const _))).mul hMR).differentiableOn).analyticOnNhd Metric.isOpen_ball
  have hz0 : (((|σ₁| + 1 / 2 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ρ' := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hev : (fun s' => Hκ s' * UnitsMellinTransform μ kL (0, s' + (l : ℂ) / 2)) =ᶠ[𝓝 (((|σ₁| + 1 / 2 : ℝ) : ℂ))]
      fun s' => ReciprocalGammaProduct 𝕜 l p p' (0, s') * Bh (s' + (l : ℂ) / 2) * UnitsMellinTransform μ kR (0, s' + (l : ℂ) / 2) := by
    have o1 : {s' : ℂ | σ₁ < s'.re} ∈ 𝓝 (((|σ₁| + 1 / 2 : ℝ) : ℂ)) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp only [Set.mem_setOf_eq, ofReal_re]; linarith [le_abs_self σ₁])
    filter_upwards [o1, Metric.isOpen_ball.mem_nhds hz0] with s' h1 h2 using band s' h1 h2
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0 : ℂ) ρ').isPreconnected hz0 hev
  intro s hs
  have := hall (hsub hs)
  simpa only [sub_add_cancel] using this

end GeneralLinearForms.Proofs₂.RealWhittakerCutoff
