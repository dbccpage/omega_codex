import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Construction
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.ScalarRing
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.NormalLocalDomain
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.LocalExtension
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.InducedCocycle
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.ClassicalPointInjectivity
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.HeckePolynomialGerm
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings

theorem reduce (hM : MarksEx) (hI : ArtinGalois.Fam.AutomorphicInputs) : ArtinGalois.J3.F_R_model_Y :=
  assemble ringsT (ringsW_of (wInj_of_automorphicInputs hI)) ringsO (hPart_of_automorphicInputs hI) hM hI.llc psiEx

end ArtinGaloisProofs.DeformationModelRings
