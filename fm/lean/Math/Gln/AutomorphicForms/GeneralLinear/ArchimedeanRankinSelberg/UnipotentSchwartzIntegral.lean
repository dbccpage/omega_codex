import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def UnipotentSchwartzIntegralBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (N : ℕ), ∃ C : ℝ, ∀ (t : Fin n → 𝕜) (o : GL (Fin n) 𝕜), IsUnitaryGL o → (∀ i, t i ≠ 0) →
  ∫⁻ u, ‖Ψ (of.symm ((nN u).val * diagonal t * o.val))‖ₑ ∂(Measure.pi fun _ => μ) ≤ ENNReal.ofReal (C * ∏ j : Fin n, (md (t j))⁻¹ ^ j.val * ((1 + ‖t j‖) ^ N)⁻¹)

end GeneralLinearForms.ArchimedeanRankinSelberg
