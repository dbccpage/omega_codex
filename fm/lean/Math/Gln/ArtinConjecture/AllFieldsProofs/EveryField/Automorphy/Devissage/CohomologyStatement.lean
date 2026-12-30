import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.ParametersAllPlaces
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison

def Step34J : Prop := DevissageAbsence → YZeroRes → BarKills → DualKills → CohBridge → CoefFacts → FieldEq → FixedCover → FrobMatch →
  SphExist → ArtinAllFieldsProofs.EfAuto.Step34

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
