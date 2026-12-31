import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.StokesSimplex
import Gln.ArtinConjecture.GaloisFields.Analysis.DifferentialForms.PrismHomotopy
set_option autoImplicit false
namespace ArtinGalois.Z

theorem stokes_simplex_holds : ArtinGalois.Z.StS := by
  unfold ArtinGalois.Z.StS ForallFiniteDimensionalSets
  intro E _ _ _ O hO n β c hβ hc
  exact ArtinGaloisProofs.SimplexStokesLemmas.stokes_simplex O hO n β c hβ hc

theorem homInv_holds : ArtinGalois.Z.HomInv := by
  unfold ArtinGalois.Z.HomInv ForallFiniteDimensionalSets
  intro E _ _ _ O hO n β h hβ hcl hh
  exact ArtinGaloisProofs.SimplexStokesLemmas.hom_main O hO n β h hβ hcl hh

end ArtinGalois.Z
