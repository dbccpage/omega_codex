import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.GeometricFrobenius
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.MonomialEpsilon
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
def ParameterLemmaTraceForm : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.BrauerParameterFamilies.BrauerCore → ArtinGalois.BrauerParameterFamilies.LayerTr → LocFinF →
  ArtinGalois.BrauerLocalParameter.ImSurj → ArtinGalois.BrauerParameterFamilies.SumParameterFiniteComponent → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
def BrauerCoreFamiliesOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops → ArtinGalois.E.FunGam → ArtinGalois.E.ParameterEqOfGammaFactorEq → ArtinGalois.BaseChangeIntermediate.FunSum →
  ArtinGalois.BaseChangeIntermediate.BrauerD → ArtinGalois.InducedFamilyCharacter.IndTr → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.BrauerParameterFamilies.BrauerCore
end ArtinGalois.AutomorphicHeckeAnalysis
