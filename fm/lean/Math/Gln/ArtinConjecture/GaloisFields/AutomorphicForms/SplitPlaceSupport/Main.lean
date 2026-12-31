import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.SplitPlaceSupport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaceSupport.PrincipalSeries
open scoped Classical
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.splitSupp_holds : ArtinGalois.Fam.SplitSupp := by
  unfold ArtinGalois.Fam.SplitSupp
  intro k k' _ _ d s σ η C hd v w hw hne A A' uA uA' hW
  have sv := ArtinGaloisProofs.AutomorphicInductionSupport.split_of C hd hw hne
  exact ⟨fun h => ArtinGaloisProofs.AutomorphicInductionSupport.clause1 C hd hw sv uA uA' hW h, fun h => ArtinGaloisProofs.AutomorphicInductionSupport.clause2 C hd hw sv uA uA' hW h⟩

end
