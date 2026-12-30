import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.ConnectConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.HodgeTateFromReciprocity
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.CharacterGlobalLocal
import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.AdditivityInExtensions
import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.TamePoitouTateDuality
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.CoefficientExtension
import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopeBreakFromUnitCriterion
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicComplexCount
import Gln.ArtinConjecture.GaloisFields.Statements.CrystallineConnection.ApproximateEquality
import Gln.ArtinConjecture.GaloisFields.Statements.LocalGlobalCompatibility.LocalReciprocity
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.EigenvectorsInSpan
set_option autoImplicit false
open ArtinGalois.Data ArtinGalois.BMid ArtinGalois.Newton
namespace ArtinGalois.AutomorphyLiftingGlobalData
def LocalLanglandsInputs : Prop := LocalCorrespondence.LLC ∧ ArtinGalois.TopN.LocExists ∧ ArtinGalois.TopN.LocUnique ∧ ArtinGalois.TopN.SatRec ∧ WeilDeligneDictionary.Checks
def LiftingTheoremOfShaDuality : Prop := InvEx → ShaTwoAnnihilatorDuality → PropB7_3 ∧ TheoremB7_4
def SlopeBreakOfCharacterSums : Prop := LemmaB1_4 → SlopesRes → ArtinGalois.BNodes4.CharacterSumsConnectedPos → LemmaB5_2 ∧ PropB5_3
def HeadLink : Prop := InvEx → ShaTwoAnnihilatorDuality → Claims → DataExist → LemmaB1_1 → LemmaB1_4 → SlopesRes → ArtinGalois.BNodes4.CharacterSumsConnectedPos →
  LocalLanglandsInputs → RegularReciprocity.St.ReciprocityCompatibleEverywhere → CharactersWithLocalConditions.Chebotarev → SetupLarge ∧ FullAll ∧ TheoremB7_4 ∧ LinkAll
def HeadCount : Prop := BaseFieldDataClaims → B12' → B1_1 → LemmaB1_4 → ArtinGalois.EllipticPrimeRank.E1 → LocalLanglandsInputs → RegularReciprocity.St.ReciprocityCompatibleEverywhere → CharactersWithLocalConditions.Chebotarev →
  CharactersWithLocalConditions.PoitouTate → UnitaryBaseChange.UnitaryBaseChangeAscent → UnitaryBaseChange.UnitaryBaseChangeDescent → UnitaryBaseChange.UnitaryBasicFacts → UnitaryBaseChange.ExB → LemmaB3_1 ∧ LemmaB3_2 ∧ ArtinGalois.BEx.TheoremB0_2V
end ArtinGalois.AutomorphyLiftingGlobalData
