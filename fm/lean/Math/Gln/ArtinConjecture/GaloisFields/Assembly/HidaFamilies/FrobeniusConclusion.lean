import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FrobeniusConclusion
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.FirstComposition
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.Frobenius
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.FamilyFrobeniusConclusion.xFrobF_holds : ArtinGalois.Fam.FamilyFrobeniusConclusion.XFrobF :=
  ArtinGalois.Fam.FamilyFirstComposition.xFrob_holds ArtinGalois.Fam.n_ApiFake_holds ArtinGalois.Fam.F8_cen.n_Frob_holds
