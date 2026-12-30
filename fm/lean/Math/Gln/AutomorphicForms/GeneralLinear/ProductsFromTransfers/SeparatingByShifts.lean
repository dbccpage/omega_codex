import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.UnramifiedHeckeCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ComplexPlaces

def MultisetSeparationByShifts : Prop := ∀ (ι : Type) [Fintype ι] (σ : ι → ℂ) (A B : ι → Multiset ℂ), Function.Injective σ →
  (∀ N : ℕ, ∑ τ, (A τ).map (· + (N : ℂ) * σ τ) = ∑ τ, (B τ).map (· + (N : ℂ) * σ τ)) → A = B

end GeneralLinearForms.ProductsFromTransfers
