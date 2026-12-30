import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaUnderLanglands
def CasselmanShalikaInertOfLocalLanglands : Prop := (∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r) → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.ShintaniFormulaUnramified
end ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaUnderLanglands
