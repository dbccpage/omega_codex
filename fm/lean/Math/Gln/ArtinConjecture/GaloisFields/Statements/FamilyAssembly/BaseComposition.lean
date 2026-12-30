import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.ConclusionStatement
import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.AxisStatement
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilyBaseComposition
open ArtinGalois.Fam

def F0Q : Prop := ArtinGalois.BNodes2.DihedralStepTotallyRealClaims → ArtinGalois.BNodes2.TwoStepTowerUnramifiedClaims → ArtinGalois.BNodes6.I9Onto → ArtinGalois.BNodes2.ReflectionPrimesClaims → F0_join

def C_F0 : Prop := F0_join.N_join → F0K_dat.N_join → F0K_dat.FieldDisjointnessProperties → F0K_dat.ExistsPlaceAbovePOutside → F0K_dat.CongruenceSubgroupTorsionFree₂ → F0K_dat.PlaceNormIsPower →
  F0_join.GaloisAndPlaceProperties → F0_join.CharacterAndWeightProperties → F0_join.POm → AxisGen → MuInf → F0Q
end ArtinGalois.Fam.FamilyBaseComposition
