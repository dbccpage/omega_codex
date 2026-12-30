import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ArchimedeanFactors

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker

def CapelliEigenvalueViaKernels : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (l : Multiset ℂ), μ.IsAddHaarMeasure →
  ∃ 𝓕 : Set (GL (Fin n) 𝕜 → ℂ), (∀ F ∈ 𝓕, IsRapidlyIntegrableKernel μ F ∧ IsRapidlyIntegrableKernel μ fun x => conj (F x)) ∧ ∀ h : GL (Fin n) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) h →
    ((∀ u g, capelli (MonoidHom.id _) u h g = (l.map (u + ·)).prod * h g) ↔ ∀ F ∈ 𝓕, ∀ g, Rb μ (MonoidHom.id _) F h g = 0)

end GeneralLinearForms.ArchimedeanModels
