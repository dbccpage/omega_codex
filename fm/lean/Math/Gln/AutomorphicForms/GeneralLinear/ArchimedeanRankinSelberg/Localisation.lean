import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Descent

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def EqOfTestIntegralsEq : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (l : ℕ) (x : CharacterEntry) (c₁ c₂ : (Fin l → Fin 1 → 𝕜) × 𝕜ˣ → ℂ) (a : 𝕜ˣ), Continuous c₁ → Continuous c₂ →
  (∀ (α : 𝕜 → ℂ) (η : (Fin l → Fin 1 → 𝕜) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α → HasCompactSupport α → 0 ∉ tsupport α → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η → HasCompactSupport η →
    ∫ v, η v * UnitsIntegral μ (fun τ => α τ.val * md τ.val / ch x τ * c₁ (v, a / τ)) ∂muM μ l 1 = ∫ v, η v * UnitsIntegral μ (fun τ => α τ.val * md τ.val / ch x τ * c₂ (v, a / τ)) ∂muM μ l 1) → ∀ p, c₁ p = c₂ p

end GeneralLinearForms.ArchimedeanRankinSelberg
