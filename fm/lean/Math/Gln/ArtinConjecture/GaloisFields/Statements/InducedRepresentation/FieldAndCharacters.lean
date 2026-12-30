import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremMeasure
set_option autoImplicit false
open ArtinGalois.Data ArtinGalois.BMid
namespace ArtinGalois.AutomorphyLiftingGlobalData
def BaseFieldDataClaims : Prop := (∀ d : I1, d.Claims) ∧ ∀ (d1 : I1) (d : I2 d1), d.Claims
def DihedralFieldOfPoitouTate : Prop := BaseFieldDataClaims → CharactersWithLocalConditions.Chebotarev → CharactersWithLocalConditions.PoitouTate → AuxiliaryFieldExists
def DihedralCharacterOfFieldClaims : Prop := BaseFieldDataClaims → AnticyclotomicCharacterExists
def DihedralAutomorphyOfCharacter : Prop := BaseFieldDataClaims → B12' → B1_1 → LemmaB3_1 → AuxiliaryFieldExists → AnticyclotomicCharacterExists → LemmaB3_2
def Q_gl : Prop := BaseFieldDataClaims → UnitaryBaseChange.UnitaryBaseChangeAscent → UnitaryBaseChange.UnitaryBaseChangeDescent → UnitaryBaseChange.UnitaryBasicFacts → UnitaryBaseChange.ExB → ArtinGalois.UnitaryFormCount.BoundedBaseChangeMultiplicity → ArtinGalois.UnitaryFormCount.DCount → GLCount
def Q_low : Prop := BaseFieldDataClaims → RegularReciprocity.St.ReciprocityCompatibleEverywhere → CharactersWithLocalConditions.Chebotarev → ArtinGalois.EllipticPrimeRank.E1 → BreakUnit → LemmaB3_2 → GLCount → FloorFin →
  ArtinGalois.BEx.TheoremB0_2V
end ArtinGalois.AutomorphyLiftingGlobalData
