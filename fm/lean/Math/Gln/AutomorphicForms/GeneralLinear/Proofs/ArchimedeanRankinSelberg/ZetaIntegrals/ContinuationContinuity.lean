import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.StripBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaContinuationContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.WhittakerTypeRightTranslate → JacquetFunctionals.InducedSpaceStability → ArchimedeanWhittaker.St_wf → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ArchimedeanWhittakerIntegrals.PhragmenLindelofStrip₂ → WeakEquationPermTranslateInvariance → St_P5 → ZetaIntegralsHolomorphicFarOut → TranslatedEquationJointlyContinuous := by
  intro hwtr hk1d hwf heb hpl hgg hP5 hzhc 𝕜 _ _ _ μ hμ n r hr ν hν β X W hβ hX hW hG f hf
  have hW' : IsWhittakerTypeWithGauges (-1) (Wf μ (-1) X f) := (hwf 𝕜 μ r (-1) hμ (by simp) X).1 f hf
  obtain ⟨σ, hd, hi, -, hc⟩ := hzhc 𝕜 μ hμ.1 n r hr ν hν W _ hW hW'
  have key : ∀ y z, ∃ E : ℂ → ℂ, IsEntireBoundedInStrips E ∧ ∃ σ' : ℝ, ∀ s : ℂ, σ' < s.re →
      ze μ ν hr.le (fun g => W (g * y)) (fun h => Wf μ (-1) X f (h * z)) s * GaussianGammaProductLeft 𝕜 (entrySums β X) s = E s ∧
      zd μ ν (fun g => W (g * y)) (fun h => Wf μ (-1) X f (h * z)) (-s) * characterSignPow 𝕜 n X * GaussianGammaProductRight 𝕜 (entrySums β X) (-s) = E (-s) := by
    intro y z
    have hz : (fun h => Wf μ (-1) X f (h * z)) = Wf μ (-1) X (fun x => f (x * z)) := by
      funext h; simp only [Wf, mul_assoc]
    obtain ⟨E, σ', hE, h⟩ := hP5 𝕜 μ hμ n r hr ν hν β X (fun g => W (g * y)) hβ hX ((hwtr 𝕜 μ hμ.1 n 1 W y).1 hW).1
      ((hgg 𝕜 μ hμ n _ (MonoidHom.id _) β W hG).2.1 y) _ ((hk1d 𝕜 r X f f hf hf).2.2.2.2 z)
    rw [← hz] at h
    exact ⟨E, hE, σ', fun s hs => ⟨(h s hs).2.1, (h s hs).2.2.2.2⟩⟩
  choose E hE σ' hEq using key
  have hR : ∀ y z (s : ℂ), σ < s.re →
      ze μ ν hr.le (fun g => W (g * y)) (fun h => Wf μ (-1) X f (h * z)) s * GaussianGammaProductLeft 𝕜 (entrySums β X) s = E y z s := fun y z =>
    idR _ _ σ (σ' y z) ((hd y z).1.mul (heb 𝕜 (entrySums β X)).1.differentiableOn) (hE y z).1 (fun s hs => (hEq y z s hs).1)
  have hL : ∀ y z (s : ℂ), s.re < -σ →
      zd μ ν (fun g => W (g * y)) (fun h => Wf μ (-1) X f (h * z)) s * characterSignPow 𝕜 n X * GaussianGammaProductRight 𝕜 (entrySums β X) s = E y z s := fun y z =>
    idL _ _ (-σ) (-σ' y z) (((hd y z).2.mul_const _).mul (heb 𝕜 (entrySums β X)).2.1.differentiableOn) (hE y z).1 (fun s hs => by
      have := (hEq y z (-s) (by rw [neg_re]; linarith)).2
      rwa [neg_neg] at this)
  refine ⟨E, σ, ?_, hE, fun y z s hs => ?_⟩
  · have hj := jc hpl (fun (p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜) => E p.1 p.2) (fun p => hE _ _) σ ?_
    · exact hj.comp (f := fun p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 × ℂ => ((p.1, p.2.1), p.2.2)) (by fun_prop)
    rintro ⟨y₀, z₀⟩ a ha ε hε
    obtain ⟨C, hC0, hC⟩ := eb' heb 𝕜 (entrySums β X) (-|a|) |a|
    set g : ℝ := ‖characterSignPow 𝕜 n X‖ with hg
    have hg0 : 0 ≤ g := norm_nonneg _
    set D : ℝ := (1 + g) * C + 1 with hD
    have hD0 : 0 < D := by positivity
    have hδ : 0 < ε / D := div_pos hε hD0
    have hδD : ε / D * D = ε := div_mul_cancel₀ _ hD0.ne'
    filter_upwards [hc a y₀ z₀ ha (ε / D) hδ] with p hp s hs
    rcases hs with hs | hs
    · have h1 := (hp (-s) (by rw [neg_re, hs, neg_neg])).2
      rw [neg_neg] at h1
      have hs' : s.re < -σ := by rw [hs]; linarith
      have h2 := (hC s (by rw [hs]; linarith [le_abs_self a]) (by rw [hs]; linarith [neg_abs_le a])).2
      show ‖E p.1 p.2 s - E y₀ z₀ s‖ ≤ ε
      rw [← hL _ _ s hs', ← hL _ _ s hs', ← sub_mul, ← sub_mul, norm_mul, norm_mul, ← hδD]
      calc _ ≤ ε / D * g * C := by gcongr
        _ ≤ ε / D * D := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hδ.le
          rw [hD]; nlinarith
    · have h1 := (hp s hs).1
      have hs' : σ < s.re := by rw [hs]; exact ha
      have h2 := (hC s (by rw [hs]; linarith [neg_abs_le a]) (by rw [hs]; exact le_abs_self a)).1
      show ‖E p.1 p.2 s - E y₀ z₀ s‖ ≤ ε
      rw [← hR _ _ s hs', ← hR _ _ s hs', ← sub_mul, norm_mul, ← hδD]
      calc _ ≤ ε / D * C := by gcongr
        _ ≤ ε / D * D := by
          apply mul_le_mul_of_nonneg_left _ hδ.le
          rw [hD]; nlinarith
  · have hs' : (-s).re < -σ := by rw [neg_re]; linarith
    exact ⟨(hi y z s).1 hs, hR y z s hs, ((hi y z (-s)).2 hs').1, ((hi y z (-s)).2 hs').2, hL y z (-s) hs'⟩

end GeneralLinearForms.Proofs₂.ZetaContinuationContinuity
