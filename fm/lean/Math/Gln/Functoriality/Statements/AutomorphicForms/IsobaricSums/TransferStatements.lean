import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
namespace IsobaricSumTheory
def InfinitesimalCharacterTransfer : Prop := AutomorphicRepComparison.E0 → AutomorphicRepComparison.E1 → AutomorphicRepComparison.E2 → AutomorphicRepComparison.E3 → AutomorphicRepComparison.DnR → AutomorphicRepComparison.FiniteVectorModuleTransfer → SmS → InducedInfinitesimalCharacter → InfConst
def IsobaricSumAutomorphicOfInputs : Prop := AutomorphicRepComparison.E0 → AutomorphicRepComparison.E2 → AutomorphicRepComparison.UpR → AutomorphicRepComparison.FiniteVectorModuleTransfer → AutomorphicRepresentation.Langlands → InfConst → IsobaricSumAutomorphic
def TransfersOfIsobaricAutomorphy : Prop := IsobaricSumAutomorphic → RamanujanSelberg.TotallyRealFunctorialityTheorem → TransfersAut
end IsobaricSumTheory
