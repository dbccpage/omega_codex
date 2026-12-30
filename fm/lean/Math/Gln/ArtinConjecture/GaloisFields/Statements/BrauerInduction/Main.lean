import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.CharacterExtension
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.RestrictedCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.MultiplicityConjugation
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CharacterMultiplicity
def ParameterLemmaAssembly : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → ArtinGalois.BaseChangeIntermediate.FunSum → ArtinGalois.BaseChangeIntermediate.BrauerD →
  ArtinGalois.InducedFamilyCharacter.IndTr → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.CyclicTraceRestriction.FunRes → XiUnr → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
end ArtinGalois.CharacterMultiplicity
