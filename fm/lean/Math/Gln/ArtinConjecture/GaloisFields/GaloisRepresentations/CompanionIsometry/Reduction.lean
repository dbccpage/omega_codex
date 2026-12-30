import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CompanionIsometry.GlobalComparison
set_option autoImplicit false
namespace ArtinGaloisProofs.TensorDualHomDimension
theorem head (hB : ArtinGalois.EL.WDb) : ArtinGalois.LocalConstantReductions.MonomialFactorReduction :=
  fun _ hMain _ hO hM h22 => main hB hMain.llc hMain.glob hO hM h22
end ArtinGaloisProofs.TensorDualHomDimension
