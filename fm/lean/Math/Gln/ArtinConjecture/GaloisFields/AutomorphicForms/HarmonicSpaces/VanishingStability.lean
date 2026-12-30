import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.BottomDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.HeckeStable
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicCochainModel

theorem lowDegreeHarmonicVanishing_holds : NoHarmonicCochainsBelowBottomDegree := by
  unfold NoHarmonicCochainsBelowBottomDegree
  intro h B D Uw S A M i hi
  exact ArtinGaloisProofs.c3.low h D M i hi

theorem c3stab_holds : C3stab := by
  unfold C3stab
  intro _ B D Uw S A M w _ tw y hy
  exact ArtinGaloisProofs.c3.stab M w tw hy

end ArtinGalois.HarmonicCochainModel
