import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GlobalUnitsDense
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GaloisAction
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Coordinates
set_option autoImplicit false
namespace ArtinGalois.Fam.WeightGaloisAction

theorem pDense_holds : ArtinGalois.Fam.WeightGaloisAction.PDense := ArtinGaloisProofs.WeightGaloisAction.pDense

theorem n_sig_holds : ArtinGalois.Fam.WeightGaloisAction.N_sig := by
  unfold ArtinGalois.Fam.WeightGaloisAction.N_sig
  intro hN
  exact ArtinGaloisProofs.WeightGaloisAction.galois_action_of_dense_of_norm ArtinGaloisProofs.WeightGaloisAction.pDense hN

theorem n_coord_holds : ArtinGalois.Fam.WeightGaloisAction.N_coord := by
  unfold ArtinGalois.Fam.WeightGaloisAction.N_coord
  intro _ hT hW hD
  exact ArtinGaloisProofs.WeightGaloisAction.coordinates_of_split ArtinGaloisProofs.WeightGaloisAction.pDense hT hW hD
end ArtinGalois.Fam.WeightGaloisAction
