import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SolubleTowerLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays

def SolubleExtensionInduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒯 : ∀ (k : Type) [Field k] [NumberField k] [Algebra F k], Prop),
  (∀ (k : Type) [Field k] [NumberField k] [Algebra F k], Module.finrank F k = 1 → 𝒯 k) →
  (∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra F k] [Algebra F K] [Algebra k K] [IsScalarTower F k K] [IsGalois k K], (Module.finrank k K).Prime → 𝒯 k → 𝒯 K) →
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [IsGalois F K], Group.IsSolvable Gal(K/F) → 𝒯 K

end GeneralLinearForms.SolubleTowerLemmas
