import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpKernels

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def LpF {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (e : Fin d → V) (Φ : V → ℂ) (y : V) : ℂ := Φ y - ∑ i, fderiv ℝ (fun z => fderiv ℝ Φ z (e i)) y (e i)
def LaplacianPowerFundamentalSolution : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (lam : Measure V), lam.IsAddHaarMeasure → ∀ (x₀ : V) (N : ℕ), ∃ (d m : ℕ) (e : Fin d → V) (G : V → ℂ), ContDiff ℝ N G ∧
  ∀ Φ : V → ℂ, ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ → Φ x₀ = ∫ y, G y * ((LpF e)^[m] Φ) y ∂lam

end GeneralLinearForms.ArchimedeanModels
