import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.FromHypotheses
set_option autoImplicit false
namespace ArtinGalois.Fam.F8_cen

theorem n_join_holds : N_join := by
  unfold N_join
  intro fr li ch un
  unfold ArtinGalois.Fam.N_F8_2b
  intro _ hUp hIns hO hS hF
  exact ArtinGaloisProofs.F8_cen.main (fr hUp hIns hO hS hF) (li hUp hIns hO hS hF (fr hUp hIns hO hS hF)) ch
    (un hUp hIns hO hS hF) hUp hO hF

end ArtinGalois.Fam.F8_cen
