import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.WeilFormulaCutoff
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.Formula
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Wl.xWeil_holds : ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilFormulaCutoffClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilFormulaCutoffClaim ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut
  intro G _ _ _ _ _ _ _ _ H μ ν hH hμ hν hνi
  obtain ⟨β, hc, hnn, h1, hK⟩ := ArtinGaloisProofs.a12_weil.cut_exists H ν hH hν hνi
  exact ⟨β, hc, hnn, h1, hK,
    fun f hf => ArtinGaloisProofs.a12_weil.weil_lintegral H μ ν hH hμ hν hνi β hc h1 f hf,
    fun f hf => ArtinGaloisProofs.a12_weil.weil_integral H μ ν hH hμ hν hνi β hc hnn h1 f hf⟩
