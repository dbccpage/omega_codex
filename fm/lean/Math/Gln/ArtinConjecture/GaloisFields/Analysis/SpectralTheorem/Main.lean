import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.ArtinConjecture.GaloisFields.Analysis.SpectralTheorem.ContinuousCalculus
set_option autoImplicit false

theorem ArtinGalois.BaseChangeLemmaOfInputs.nSpecThm_holds : ArtinGalois.BaseChangeLemmaOfInputs.NSpecThm := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.NSpecThm ArtinGalois.AdelicMeasuresSpectralDensities.SpecThm
  intro H _ _ _ ι _ T hT
  obtain ⟨μ, hat, hC⟩ := ArtinGaloisProofs.CommutingSpectralTheorem.calc_exists T hT
  obtain ⟨Φ, h1, h2⟩ := ArtinGaloisProofs.CommutingSpectralTheorem.spec_of_calc hC
  exact ⟨Φ, μ, h1, fun w => ⟨hC.fin w, hC.supp w⟩, fun m hm => h2 m hm⟩
