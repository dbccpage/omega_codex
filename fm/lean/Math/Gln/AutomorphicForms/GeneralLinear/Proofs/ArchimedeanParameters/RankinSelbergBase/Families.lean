import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.FamilyBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergFamilies₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanRankinSelberg.TranslatedEquationJointlyContinuous → ArchimedeanRankinSelberg.ZetaMajorantFarRight → ArchimedeanRankinSelberg.DualZetaMajorantFarLeft → ArchimedeanWhittakerIntegrals.PhragmenLindelofStrip₂ → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ArchimedeanWhittaker.St_wf → ArchimedeanParameters.St_fam := by
  intro hP hmR hmL hpl heb hwf 𝕜 _ _ _ μ hμ n r hr ν hν β X W hβ hX hW hGG f hf
  have iμ : μ.IsAddHaarMeasure := hμ.1
  obtain ⟨E, σ₁, hcont, hbs, hE⟩ := hP 𝕜 μ hμ n r hr ν hν β X W hβ hX hW hGG f hf
  have hW' : IsWhittakerTypeWithGauges (-1) (Wf μ (-1) X f) := ((hwf 𝕜 μ r (-1) hμ (by simp) X).1 f hf)
  obtain ⟨hWc, hWu, r₀, B₀, M₀, hWg⟩ := hW
  obtain ⟨hWc', hWu', r₁, B₁, M₁, hWg'⟩ := hW'
  have dW : WTd 1 r₀ B₀ M₀ W := ⟨hWc, hWu, hWg⟩
  have dW' : WTd (-1) r₁ B₁ M₁ (Wf μ (-1) X f) := ⟨hWc', hWu', hWg'⟩
  obtain ⟨σ₂, hR⟩ := hmR 𝕜 μ hμ.1 n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  obtain ⟨σ₃, hL⟩ := hmL 𝕜 μ hμ.1 n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  set σ : ℝ := max (max σ₁ σ₂) (max σ₃ 0) with hσ
  have l1 : σ₁ ≤ σ := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : σ₂ ≤ σ := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : σ₃ ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have l0 : 0 ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  have eqR : ∀ y z (s : ℂ), σ < s.re → INi μ ν (archZetaIntegrand hr.le (fun g => W (g * y)) (fun h => Wf μ (-1) X f (h * z)) s) ∧
      ze μ ν hr.le (fun g => W (g * y)) (fun g => Wf μ (-1) X f (g * z)) s * GaussianGammaProductLeft 𝕜 (ArchimedeanWhittaker.entrySums β X) s = E y z s := fun y z s hs =>
    ⟨(hE y z s (l1.trans_lt hs)).1, (hE y z s (l1.trans_lt hs)).2.1⟩
  have eqL : ∀ y z (s : ℂ), s.re < -σ → INi μ ν (archDualZetaIntegrand μ (fun g => W (g * y)) (fun h => Wf μ (-1) X f (h * z)) s) ∧
      zd μ ν (fun g => W (g * y)) (fun g => Wf μ (-1) X f (g * z)) s * ArchimedeanRankinSelberg.characterSignPow 𝕜 n X * GaussianGammaProductRight 𝕜 (ArchimedeanWhittaker.entrySums β X) s = E y z s := fun y z s hs => by
    have h := hE y z (-s) (by rw [neg_re]; linarith)
    rw [neg_neg] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  refine ⟨σ, E, hcont, hbs, fun a b R => ?_, fun R s hs => ?_, fun y z s hs => (eqR y z s hs).2, fun R s hs => ?_, fun y z s hs => (eqL y z s hs).2⟩
  · set b' : ℝ := max b (σ + 1) with hb'
    set a' : ℝ := min a (-(σ + 1)) with ha'
    have q1 : σ + 1 ≤ b' := le_max_right _ _
    have q2 : a' ≤ -(σ + 1) := min_le_right _ _
    obtain ⟨GR, MR, hGRi, hGR⟩ := hR R b' b' (by linarith)
    obtain ⟨GQ, ML, hGLi, hGL⟩ := hL R a' a' (by linarith)
    obtain ⟨CE, hCE0, hCE⟩ := family_bound_aux (𝕜 := 𝕜) heb (ArchimedeanWhittaker.entrySums β X) a' b'
    set x : ℝ := |∫ p, GR p ∂(ν.prod (Measure.pi fun _ => μ))| * CE with hx
    set x' : ℝ := |∫ p, GQ p ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1)))| * ‖ArchimedeanRankinSelberg.characterSignPow 𝕜 n X‖ * CE with hx'
    have hx0 : 0 ≤ x := by positivity
    have hx0' : 0 ≤ x' := by positivity
    refine ⟨x + x', MR + ML, fun y z s B hB hy hz has hsb => ?_⟩
    have hB0 : 0 ≤ B := by linarith
    have p1 : B ^ MR ≤ B ^ (MR + ML) := pow_le_pow_right₀ hB (Nat.le_add_right _ _)
    have p2 : B ^ ML ≤ B ^ (MR + ML) := pow_le_pow_right₀ hB (Nat.le_add_left _ _)
    have p0 : 0 ≤ B ^ (MR + ML) := by positivity
    refine hpl (E y z) a' b' _ (hbs y z) (by linarith) ?_ s ((min_le_left _ _).trans has) (hsb.trans (le_max_left _ _))
    rintro w (hw | hw)
    · obtain ⟨i1, i2⟩ := eqL y z w (by rw [hw]; linarith)
      have k1 := bdL μ ν hν _ _ w i1 GQ hGLi (B ^ ML) (fun p hp => hGL W _ dW dW' y z B w hB hy hz hw.ge hw.le p hp)
      have k2 := (hCE w hw.ge (by rw [hw]; linarith)).2
      rw [← i2, norm_mul, norm_mul]
      calc _ ≤ (B ^ ML * |∫ p, GQ p ∂((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1)))|) * ‖ArchimedeanRankinSelberg.characterSignPow 𝕜 n X‖ * CE := by
            gcongr
            exact k1.trans (by gcongr; exact le_abs_self _)
        _ = B ^ ML * x' := by rw [hx']; ring
        _ ≤ B ^ (MR + ML) * x' := by gcongr
        _ ≤ (x + x') * B ^ (MR + ML) := by nlinarith
    · obtain ⟨i1, i2⟩ := eqR y z w (by rw [hw]; linarith)
      have k1 := bdR μ ν hν _ i1 GR hGRi (B ^ MR) (fun p hp => hGR W _ dW dW' y z B w hB hy hz hw.ge hw.le p hp)
      have k2 := (hCE w (by rw [hw]; linarith) hw.le).1
      rw [← i2, norm_mul]
      calc _ ≤ (B ^ MR * |∫ p, GR p ∂(ν.prod (Measure.pi fun _ => μ))|) * CE := by
            gcongr
            exact k1.trans (by gcongr; exact le_abs_self _)
        _ = B ^ MR * x := by rw [hx]; ring
        _ ≤ B ^ (MR + ML) * x := by gcongr
        _ ≤ (x + x') * B ^ (MR + ML) := by nlinarith
  · obtain ⟨G, M, hGi, hG⟩ := hR R s.re s.re (l2.trans_lt hs)
    exact ⟨G, M, hGi, fun y z B hB hy hz p hp => hG W _ dW dW' y z B s hB hy hz le_rfl le_rfl p hp⟩
  · obtain ⟨G, M, hGi, hG⟩ := hL R s.re s.re (by linarith)
    exact ⟨G, M, hGi, fun y z B hB hy hz p hp => hG W _ dW dW' y z B s hB hy hz le_rfl le_rfl p hp⟩

end GeneralLinearForms.Proofs₂.RankinSelbergFamilies₂
