import Gln.AutomorphicForms.GeneralLinear.NormTwist.Statement
import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.DegreeOneLifts
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions
def St_hLI : Prop := PrimeInduction → PrimeBaseChange → ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L], Reach k → Group.IsSolvable Gal(L/k) → Reach L ∧ HasL k L ∧ HasWeakInductions k L
end GeneralLinearForms.ProductsFromTransfers
