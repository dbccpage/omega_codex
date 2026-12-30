import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.WhittakerFunctional
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence.sphAtEx_holds : ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence.SphAtEx := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SphericalVectorExistence.SphAtEx
  intro F k _ _ _ _ _ G Q m σ t gen hK hd hcond
  obtain ⟨a, ha, hKa⟩ := hK
  have hΛ : ∃ Λ, ArtinGaloisProofs.WhittakerFunctionalNonvanishing.IsWhittakerFunctional σ Q.Dx.ψ Λ ∧ Λ (σ.π t a) ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ArtinGaloisProofs.WhittakerFunctionalNonvanishing.main_zero _ σ t a ha
    · exact ArtinGaloisProofs.WhittakerFunctionalNonvanishing.main_pos Q.Dx.ψ Q.Dx.cont Q.Dx.ne m hm σ t gen a ha hKa hd hcond
  obtain ⟨Λ, h1, h2⟩ := hΛ
  obtain ⟨W, w1, w2, w3⟩ := ArtinGaloisProofs.WhittakerFunctionalNonvanishing.finish Q.Dx.ψ σ t a hKa Λ h1 h2
  exact ⟨W, w1, w2, w3⟩
