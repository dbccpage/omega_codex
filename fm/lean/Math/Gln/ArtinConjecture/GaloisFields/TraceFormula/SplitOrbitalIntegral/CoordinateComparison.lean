import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.MeasureScaling
set_option autoImplicit false
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal
open scoped Classical ComplexConjugate NNReal ENNReal
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitLocalIntegralProportional_holds : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.SplitLocalIntegralProportional := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.SplitLocalIntegralProportional
  intro F k _ _ _ _ _ G Q N r hr
  obtain ⟨c, hc, hmp, he⟩ := ArtinGaloisProofs.SplitUnipotentCoordinates.T_mp Q N r
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (NNReal.coe_pos.2 hc))
  refine ⟨((c : ℝ) : ℂ)⁻¹, inv_ne_zero hc', fun Φ a₁ a₂ => ?_⟩
  have hI : ∫ z, ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.SplitLocalIntegrand Q N r Φ a₁ a₂ z ∂ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure Q N r =
      ((c : ℝ) : ℂ) * ∫ b, ArtinGaloisProofs.SplitUnipotentCoordinates.Hint Q N r Φ a₁ a₂ b ∂ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure Q N r := by
    simp_rw [ArtinGaloisProofs.SplitUnipotentCoordinates.splitLocalIntegrand_eq_coordinateChange]
    rw [hmp.integral_comp he, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have hH : Q.SplitSliceIntegral N r Φ a₁ a₂ = ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (((N : ℂ) - r - 1) / 2) *
      ∫ b, ArtinGaloisProofs.SplitUnipotentCoordinates.Hint Q N r Φ a₁ a₂ b ∂ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.splitKernelCoordinateMeasure Q N r := rfl
  rw [hH, hI]
  field_simp
