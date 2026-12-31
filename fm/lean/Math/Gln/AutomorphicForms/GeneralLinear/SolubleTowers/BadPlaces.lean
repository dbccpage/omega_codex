import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.PrimeDegreeStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SolubleTowerLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays

def CommonBadPlaceSetExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (ι : Type) [Finite ι] (g : ι → Form k) (B : Finset (Pl k)), (∀ i, Eigen (g i)) → ∃ S : Finset (Pl k), LevelPlaces S ∧ B ⊆ S ∧ ∀ i, ∃ a, Par (g i) S a

end GeneralLinearForms.SolubleTowerLemmas
