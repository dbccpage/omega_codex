import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.BernsteinBlockIdempotent
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinIdempotent.LocalToGlobal
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGaloisProofs.BernsteinLocalGlobalReps.bernsteinLocalReps_of_family (h : ArtinGalois.Fam.BernLocW) : ArtinGaloisProofs.BernsteinLocalGlobalReps.BernLocW := by
  intro B D c W0 hOK w hw φ0 h1 h2 h3
  obtain ⟨e, k, hbi, ⟨R, hR1, hR2⟩, hloc, hint⟩ := h B D c W0 hOK w hw φ0 h1 h2 h3
  exact ⟨e, k, hbi, ⟨R, hR1, hR2⟩, fun R hR => hloc R hR.1 hR.2, fun g hg => hint g hg.1 hg.2⟩

theorem ArtinGalois.Fam.bernLocInN_holds : ArtinGalois.Fam.BernLocInN := fun h =>
  ArtinGaloisProofs.BernsteinLocalGlobalReps.bernLocIn_of (ArtinGaloisProofs.BernsteinLocalGlobalReps.bernsteinLocalReps_of_family h)
