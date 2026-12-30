import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
set_option autoImplicit false
namespace ArtinGalois.Fam.F8B_hk3
def N_Bwd : Prop := ArtinGalois.Fam.F8B_hk2.HeckeCharTrivialOfAlmostAll → ArtinGalois.Fam.F8B_hk2.CenParC → ArtinGalois.Fam.F8B_hk2.HeckeCharComplexParameter → ArtinReciprocityBackward
def N_Fwd : Prop := ArtinGalois.Fam.F8B_hk2.HeckeCharTrivialOfAlmostAll → ArtinGalois.Fam.F8B_hk2.CenParC → ArtinGalois.Fam.F8B_hk2.HeckeCharComplexParameter → ArtinReciprocityForward
end ArtinGalois.Fam.F8B_hk3
