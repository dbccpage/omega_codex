import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def RealLocalIntegralConverges : Prop := ∀ (m : ℕ) (ν : Measure (GL (Fin m) ℝ)), NuK ν → ∀ (c : ℝ) (W : GL (Fin (m + 1)) ℝ → ℂ) (W' : GL (Fin m) ℝ → ℂ), IsWhittakerTypeWithGauges c W → IsWhittakerTypeWithGauges (-c) W' → (c = 1 ∨ c = -1) →
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → INi volume ν (archZetaIntegrand m.le_succ W W' s)

end GeneralLinearForms.ArchimedeanConverse
