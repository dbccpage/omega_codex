import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.CuspForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.ComplexSymmetry
set_option autoImplicit false

theorem ArtinGalois.ComparisonReductions.nSmall_holds : ArtinGalois.ComparisonReductions.NSmall := by
  intro hL2
  exact ArtinGaloisProofs.e_small.nSmall_of (ArtinGaloisProofs.e_small.complexExponentSymmetry_of_correspondence hL2.pq hL2.auxiliaryHypotheses₃.sch) hL2
