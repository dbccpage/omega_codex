import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.Construction
import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.MovedPlaces
import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.CompleteHeckeAlgebra
import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.InvariantRamification
set_option autoImplicit false
namespace ArtinGaloisProofs.rk_fam

theorem node_of_invUnr (hIU : InvUnr) : ArtinGalois.ReciprocityTheoremAssembly.N_K_fam :=
  family_exists_of_galois_statements gLies gSR gFin gMove hIU gTW

end ArtinGaloisProofs.rk_fam

theorem ArtinGalois.ReciprocityTheoremAssembly.n_K_fam_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_fam := ArtinGaloisProofs.rk_fam.node_of_invUnr ArtinGaloisProofs.rk_fam.invUnr
