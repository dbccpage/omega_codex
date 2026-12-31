import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.TorusWeights.TopWeightExists
set_option autoImplicit false

theorem ArtinGalois.HarmonicFormComparison.dualHasTopWeight_holds : ArtinGalois.HarmonicFormComparison.DualHasTopWeight := by
  intro B D j wt V _ _ σ ρi hW hE _
  exact ArtinGaloisProofs.TorusLaurentCharacters.top_ex D j hW hE
