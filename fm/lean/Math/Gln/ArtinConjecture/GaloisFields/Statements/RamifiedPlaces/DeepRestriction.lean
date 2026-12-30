import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalLanglandsHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorOfSums
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.DeepRestrictionLocal
def DeepResC : Prop := LocalCorrespondence.LLC → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.InertialTypeConductor.CondResLow → ArtinGalois.ConductorsOfSums.CondSumGe → ArtinGalois.DeepLocalFacts.DeepRes
end ArtinGalois.DeepRestrictionLocal
