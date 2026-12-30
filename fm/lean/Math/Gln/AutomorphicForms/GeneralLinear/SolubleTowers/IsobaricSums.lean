import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent
import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.PlacesEulerProducts
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.DegreeOneInductions
import Gln.AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.SolubleTowerLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.WeakTransferTowers GeneralLinearForms.IsobaricUniqueness

def ShiftedIsobaricSumsCombine : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (D : Fin r → RealIsobaricSum k) (x : Fin r → ℝ), ∃ Y : RealIsobaricSum k, (∀ v (a : Fin r → Multiset ℂ), (∀ j, (D j).HasIsobaricSatakeParameters v (a j)) →
  Y.HasIsobaricSatakeParameters v (∑ j, (a j).map fun z : ℂ => z * (q v ^ (-x j) : ℝ))) ∧ (∀ j i, ∃ t, Y.f t = (D j).f i ∧ Y.x t = (D j).x i + x j) ∧ ∀ t, ∃ j i, Y.f t = (D j).f i ∧ Y.x t = (D j).x i + x j

end GeneralLinearForms.SolubleTowerLemmas
