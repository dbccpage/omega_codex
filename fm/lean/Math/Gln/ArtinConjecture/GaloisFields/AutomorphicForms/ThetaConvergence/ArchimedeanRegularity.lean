import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
set_option autoImplicit false
open NumberField

namespace ArtinGalois.AutomorphicHeckeAnalysis.Th

theorem xArchReg_holds : ArtinGalois.AutomorphicHeckeAnalysis.Th.XArchReg := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Th.XArchReg ArtinGalois.AutomorphicHeckeAnalysis.Th.ArchReg
  intro hstd k _ _ g N
  exact ⟨0, fun κ _ l Φa hA m => ArtinGaloisProofs.ArchimedeanLieRegularity.main hstd g κ l Φa hA m⟩

end ArtinGalois.AutomorphicHeckeAnalysis.Th
