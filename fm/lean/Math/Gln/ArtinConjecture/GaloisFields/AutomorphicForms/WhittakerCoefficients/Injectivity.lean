import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.Pieces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.ColumnIntegralsVanish
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.TensorDecompositionPieces.whittakerCoefficientInjective₂_holds : ArtinGalois.AutomorphicHeckeAnalysis.TensorDecompositionPieces.WhittakerCoefficientInjective₂ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.TensorDecompositionPieces.WhittakerCoefficientInjective₂
  intro _
  unfold ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K' _ _ hS T gc _ g n O hn Tw hN i τ φ hφ hW
  obtain ⟨f, ⟨hfc, -⟩, hφsp⟩ := hφ
  by_contra hne
  have hcf : RamanujanSelberg.IsCuspForm φ := ArtinGaloisProofs.WhittakerCoefficientInjective.isCuspForm_of_mem_span (by omega) hfc hφsp hne
  have hz := ArtinGaloisProofs.WhittakerCoefficientInjective.columnIntegral_eq_zero_of_whittaker_eq_zero (g.Z (2 * n + 1)) (ArtinGaloisProofs.B3span.continuous_of_mem_spanOfForm hφsp) (ArtinGaloisProofs.B3span.left_invariant_of_mem_spanOfForm hφsp)
    (ArtinGaloisProofs.B3span.bounded_of_mem_spanOfForm hφsp) hW
  have hΨ : ArtinGalois.F3G.IsAdeleClassAddChar (g.Z (2 * n + 1)).ψ := ⟨(g.Z _).cont, (g.Z _).triv⟩
  obtain ⟨x, hx⟩ := ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds ⟨ArtinGalois.GlobalWhittakerIntegral.shearI_holds, ArtinGalois.GlobalWhittakerIntegral.linI_holds, ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds, ArtinGalois.GlobalWhittakerIntegral.cuspI_holds⟩
    ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds _ (g.Z (2 * n + 1)).ψ hΨ (ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds _ _ hΨ (g.Z _).ne) (2 * n + 1) φ hcf
  exact hx (hz x)
