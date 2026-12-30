import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.ConvolutionAdditivity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.comp_of : ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.ConvolutionIsTestFunction → ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.Comp := by
  intro hT k _ _ r Z hr Sg α β₁ β₂ c hα hβ₁ hβ₂
  refine ⟨ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements.conv Z (fun g => star (β₁ g⁻¹) + c * star (β₂ g⁻¹)) α, hT k r Z hr Sg α β₁ β₂ c hα hβ₁ hβ₂,
    fun φ hφ => ?_⟩
  have cα := ArtinGaloisProofs.CapelliSmoothing.continuous_of_Smo hα.1
  have sα := hα.2.2.1
  have cψ := ArtinGaloisProofs.CapelliSmoothing.R_cont Z α φ cα sα hφ
  have cinv : ∀ β : RamanujanSelberg.G k r → ℂ, ArtinGalois.AdelicMeasuresSpectralDensities.IsAdelicTestFunction₂ Sg β →
      Continuous (fun g => star (β g⁻¹)) ∧ HasCompactSupport (fun g => star (β g⁻¹)) := by
    intro β hβ
    refine ⟨continuous_star.comp (ArtinGaloisProofs.CapelliSmoothing.continuous_of_Smo hβ.2.1), ?_⟩
    have hs : HasCompactSupport (fun g => β g⁻¹) := hβ.2.2.1.comp_homeomorph (Homeomorph.inv (RamanujanSelberg.G k r))
    exact hs.comp_left (star_zero _)
  obtain ⟨c1, s1⟩ := cinv β₁ hβ₁
  obtain ⟨c2, s2⟩ := cinv β₂ hβ₂
  have cγ : Continuous fun g => star (β₁ g⁻¹) + c * star (β₂ g⁻¹) := c1.add (continuous_const.mul c2)
  have sγ : HasCompactSupport fun g => star (β₁ g⁻¹) + c * star (β₂ g⁻¹) := s1.add s2.mul_left
  rw [ArtinGaloisProofs.CapelliSmoothing.R_add Z _ _ _ c c1 s1 c2 s2 cψ]
  exact ArtinGaloisProofs.CapelliSmoothing.conv_eq Z _ α φ cγ sγ cα sα hφ
