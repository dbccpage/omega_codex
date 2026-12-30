import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SolubleTowerLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays

def WeakLiftsDegreeOne : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], Module.finrank F k = 1 → HasL F k

end GeneralLinearForms.SolubleTowerLemmas
