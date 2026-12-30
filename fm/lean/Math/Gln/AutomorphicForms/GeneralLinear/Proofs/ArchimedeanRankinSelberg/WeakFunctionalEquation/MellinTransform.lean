import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.SignInvariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.EntireOfWeakEquation → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ZetaMajorantFarRight → DualZetaMajorantFarLeft → IntegralHolomorphicUnderMajorant → WhittakerBlockIntegrable → WeakIdentityEntireFunction := by
  intro _ hM hiw hR hL _ hyi 𝕜 _ _ _ μ hμ n r hr ν hν W W' kL kR e hW hW' hkL hkR hWK
  have := hμ
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨c0, u0, r₀, B₀, M₀, g0⟩ := id hW
  obtain ⟨c1, u1, r₁, B₁, M₁, g1⟩ := hW'
  have dW : WTd 1 r₀ B₀ M₀ W := ⟨c0, u0, g0⟩
  have dW' : WTd (-1) r₁ B₁ M₁ W' := ⟨c1, u1, g1⟩
  obtain ⟨σR, hR⟩ := hR 𝕜 μ hμ n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  obtain ⟨σL, hL⟩ := hL 𝕜 μ hμ n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  have b1 : HasEntriesBoundedBy 1 (1 : GL (Fin n) 𝕜) := ((hiw 𝕜 n).2.2.1 1 (hiw 𝕜 n).2.1).1
  have b1' : HasEntriesBoundedBy 1 (1 : GL (Fin r) 𝕜) := ((hiw 𝕜 r).2.2.1 1 (hiw 𝕜 r).2.1).1
  have I1 : ∀ s : ℂ, σR < s.re → INi μ ν (archZetaIntegrand hr.le W W' s) := fun s hs => by
    obtain ⟨G, M, hG, hb⟩ := hR 1 s.re s.re hs
    refine iwasawaIntegrable_of_majorant μ hν _ (measurable_archZetaIntegrand₃ hr.le W W' c0 c1 s) G hG fun p hp => ?_
    have := hb W W' dW dW' 1 1 1 s le_rfl b1 b1' le_rfl le_rfl p hp
    simpa using this
  have I2 : ∀ s : ℂ, s.re < -σL → INi μ ν (archDualZetaIntegrand μ W W' s) := fun s hs => by
    obtain ⟨G, M, hG, hb⟩ := hL 1 s.re s.re hs
    refine INi_zdI_of_dominated μ hν W W' c0 c1 s G hG fun p hp => ?_
    have := hb W W' dW dW' 1 1 1 s le_rfl b1 b1' le_rfl le_rfl p hp
    simpa using this
  have us : ∀ (s : ℂ) (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)), inI (archZetaIntegrand hr.le W W' s) p.1 p.2 = inI (archZetaIntegrand hr.le W W' 0) p.1 p.2 * ch (0, s) (dt (D p)) :=
    fun s p => by rw [archZetaIntegrand_eq_zero_mul_quasiChar_det]; exact inI_mul₂ _ (fun x => ch (0, s) (dt x)) p
  have zs : ∀ (s : ℂ) (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)), inI (archDualZetaIntegrand μ W W' s) p.1 p.2 = inI (archDualZetaIntegrand μ W W' 0) p.1 p.2 * ch (0, s) (dt (D p)) :=
    fun s p => by rw [archDualZetaIntegrand_eq_zero_mul_quasiChar_det]; exact inI_mul₂ _ (fun x => ch (0, s) (dt x)) p
  have J1 : ∀ σ : ℝ, σR < σ → Integrable (fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => inI (archZetaIntegrand hr.le W W' 0) p.1 p.2 * (md (dt (D p)).val ^ σ : ℝ))
      (ν.prod (Measure.pi fun _ => μ)) := fun σ h => by
    have := I1 σ (by simpa using h)
    unfold INi at this
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only; rw [us, chr]
  have J2 : ∀ σ : ℝ, σ < -σL → Integrable (fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => inI (archDualZetaIntegrand μ W W' 0) p.1 p.2 * (md (dt (D p)).val ^ σ : ℝ))
      (ν.prod (Measure.pi fun _ => μ)) := fun σ h => by
    have := I2 σ (by simpa using h)
    unfold INi at this
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only; rw [zs, chr]
  have hme : ∀ t : 𝕜ˣ, md (eps 𝕜 n ^ r * t : 𝕜ˣ).val = md t.val := fun t => by
    rw [Units.val_mul, modulus_mul₈]
    have : md ((eps 𝕜 n ^ r : 𝕜ˣ) : 𝕜) = 1 := by simp [md, eps]
    rw [this, one_mul]
  have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  obtain ⟨E, hE, h1, h2⟩ := hM 𝕜 μ hμ (GL (Fin r) 𝕜 × (Fin r → 𝕜)) (GL (Fin r) 𝕜 × (Fin r → 𝕜)) (ν.prod (Measure.pi fun _ => μ)) (ν.prod (Measure.pi fun _ => μ))
    (fun p => dt (D p)) (fun p => eps 𝕜 n ^ r * dt (D p)) (fun p => inI (archZetaIntegrand hr.le W W' 0) p.1 p.2) (fun p => e * inI (archDualZetaIntegrand μ W W' 0) p.1 p.2) kL kR (max σR σL)
    l_meas (l_meas.const_mul _) hkL hkR (fun σ h => J1 σ (lt_of_le_of_lt (le_max_left _ _) h))
    (fun σ h => by
      simp only [hme, mul_assoc]
      exact (J2 σ (by have := le_max_right σR σL; linarith)).const_mul e)
    (fun a => by
      have k1 := integrable_mul_kernel_comp _ _ l_meas _ kL hkL (σR + 1) (J1 (σR + 1) (by linarith)) a
      have k2 := integrable_mul_kernel_comp _ _ l_meas _ kR hkR (-σL - 1) (J2 (-σL - 1) (by linarith)) (eps 𝕜 n ^ r * a)
      have w := hWK a
      rw [IN_mul μ ν _ (fun t => kL (a * t)) k1, IN_mul μ ν _ (fun t => kR (eps 𝕜 n ^ r * a * t)) k2, ← integral_const_mul] at w
      rw [w]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      rw [mul_assoc, mul_left_comm a, mul_assoc])
    0
  refine ⟨E, max σR σL, hE, fun s hs => ?_⟩
  have s1 : σR < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have s2 : (-s).re < -σL := by have := le_max_right σR σL; simp only [neg_re]; linarith
  refine ⟨I1 s s1, ?_, fun x => ?_, I2 (-s) s2, ?_⟩
  · rw [← h1 s hs]; unfold ze; rw [IN_eq μ ν _ (I1 s s1)]
    congr 1; exact integral_congr_ae (ae_of_all _ fun p => us s p)
  · simpa using hyi 𝕜 μ hμ n r hr W hW x 1
  · rw [← h2 (-s) (by simp only [neg_re]; linarith)]; unfold zd; rw [IN_eq μ ν _ (I2 (-s) s2)]
    simp only [quasiChar_sign_pow_mul, mul_assoc, integral_const_mul, ← zs]
    ring

end GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel
