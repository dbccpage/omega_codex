import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepConductor
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorOfSums
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.SumConductorAdditivity
def SumConductorBoundOfConductors : Prop := WeilDeligneDictionary.Conductors → ArtinGalois.StepConductorPieces.ConductorDirectSum
def CondSumGeC : Prop := WeilDeligneDictionary.Conductors → ArtinGalois.ConductorsOfSums.CondSumGe
end ArtinGalois.SumConductorAdditivity
