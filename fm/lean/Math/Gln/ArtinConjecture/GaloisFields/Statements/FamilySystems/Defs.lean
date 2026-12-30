import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralTheorem
import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.RankinSelbergHypotheses
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
abbrev In : Prop := ArtinGalois.CuspFormRankinSelbergHypotheses.All
abbrev Cmp : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Comp
def InAll : Prop := In
def ConductorDictionaryOfLLC : Prop := In → LocalCorrespondence.LLC → Cmp → ConductorInfCharCompat
def BCondEps : Prop := LocalCorrespondence.LLC → Cmp → CondEps
def BLevCond : Prop := In → LocalCorrespondence.LLC → LevCond
def StrongMultiplicityOneOfInputs : Prop := In → StrongMultiplicityOne₆
def ExponentBoundOfLLC : Prop := In → LocalCorrespondence.LLC → Cmp → MuellerSpehBound
def RamanujanSupercuspidalOfLLC : Prop := In → LocalCorrespondence.LLC → Cmp → ConductorInfCharCompat → CaraianiRamanujanSupercuspidal
def RankinSelbergFiniteOfLLC : Prop := In → LocalCorrespondence.LLC → Cmp → RankinSelbergFinitePart
def RankinSelbergFunEqOfLLC : Prop := In → LocalCorrespondence.LLC → Cmp → RankinSelbergFunctionalEq
def LabesseBaseChangeOfLLC : Prop := In → LocalCorrespondence.LLC → ConductorInfCharCompat → LabesseBaseChange
def LabesseDescentOfLLC : Prop := In → LocalCorrespondence.LLC → ConductorInfCharCompat → LabesseDescentSupercuspidal
def NSatake : Prop := SatakeG
def CompactUnitaryTraceFormulaClaim : Prop := CompactUnitaryTraceFormula
def ConductorTensorOfLLC : Prop := In → LocalCorrespondence.LLC → TensorConductorInequality
def NCondDeep : Prop := In → LocalCorrespondence.LLC → CondDeep
def FixedFormExponentBoundReduction : Prop := Tree → MuellerSpehFixedFormBound
def ReductionToTensorConductorFormula : Prop := Tree → TensorConductorInequality → EulerFactorUniformBound
def HTReduction : Prop := Tree → EulerFactorUniformBound → HarcosThornerConvexityBound
def NBr : Prop := Tree → EulerFactorUniformBound → HarcosThornerConvexityBound → Br
def BrumleyThornerZamanReduction : Prop := Tree → EulerFactorUniformBound → HarcosThornerConvexityBound → BrumleyThornerZaman
def NSieve : Prop := In → SatakeG → Sieve
def NSpecThm : Prop := SpecThm
def WhittakerSobolevClaim : Prop := WhittakerSobolevInequality
def SpectralMeasureExistsOfSatake : Prop := SpecThm → SatakeG → SpectralMeasureExists
def NStep1 : Prop := In → Tree → SpecThm → SatakeG → Step1
def NStep3 : Prop := In → Tree → SatakeG → Sieve → Step1 → SpectralMeasureExists → SpectralMeasureNoShifts
def SpectralMeasureReduction : Prop := Tree → SpecThm → SatakeG → WhittakerSobolevInequality → SpectralMeasureNoShifts → SpectralMeasureExistsBounded
def SecondSpectralMeasureReduction : Prop := In → Tree → SpecThm → SatakeG → WhittakerSobolevInequality → SpectralMeasureNoShifts → SpectralMeasureExistsBounded → SMb
def NSMc : Prop := In → Tree → SpecThm → SatakeG → WhittakerSobolevInequality → SpectralMeasureNoShifts → SpectralMeasureExistsBounded → SMc
end ArtinGalois.BaseChangeLemmaOfInputs
