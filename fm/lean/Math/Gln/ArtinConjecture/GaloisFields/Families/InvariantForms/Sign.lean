import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SignTransport
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam

theorem h0_sign_N2_holds : H0_sign_N2 := fun hS hF => ArtinGaloisProofs.GenEigenSign.sign_of hS hF

end ArtinGalois.Fam
