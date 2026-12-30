import Gln.AutomorphicForms.GeneralLinear.Background.FieldClasses
import Gln.AutomorphicForms.GeneralLinear.Background.NearlyEquivalentForms
import Gln.AutomorphicForms.GeneralLinear.Background.TransferHypotheses
import Gln.AutomorphicForms.GeneralLinear.Background.DiagonalCharacterForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.FieldsBelow
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets

def RiemannHypothesisAlongTransfers : Prop := ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L], StF k L → RiemannHypothesisCuspForms k → RiemannHypothesisCuspForms L

end GeneralLinearForms.FieldsBelow
