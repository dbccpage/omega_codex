import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LocalZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.LocalZetaFunction
def LevelSchwartzBruhatIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) (t : (v.adicCompletion k)), 0 < n → t ≠ 0 → ‖t‖ < 1 → PsU n t ∈ TsF (v.adicCompletion k) n ∧ ∃ V₀ : ℂ, V₀ ≠ 0 ∧ ∀ (H : Type) [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (C : ℝ) (e : ℤ) g,
  HasLevelAlong v j t Φ → (∀ h, ‖Φ h‖ ≤ C) → LocalMatrixIntegral μ j (restrictToDetValuation e (PsU n t)) Φ g = if e < 0 then 0 else V₀ * ∫ τ, ∫ b : Blk n 1 → (v.adicCompletion k), (if h : τ ≠ 0 ∧ Valued.v τ = WithZero.exp (-e) ∧ ∀ p, ‖b p‖ ≤ 1 then
    Φ (g * j (uni b * blockScalarDiagonal 1 (Units.mk0 τ h.1))) else 0) ∂(Measure.pi fun _ => μ) ∂μ
def CoefficientTranslationLinearity : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (p : ℕ) (μ : G k n →₀ ℂ) (Φ : G k n → ℂ), Continuous Φ → co c p (act μ Φ) = act μ (co c p Φ)
def UnipotentWhittakerCutoff : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (M : (Ad k)ˣ), IsUnramifiedCharacterOff c {v}ᶜ → 0 < n → ∃ (μ₁ : G k (n + 1) →₀ ℂ) (M' : (Ad k)ˣ) (U : Set (G k (n + 1))), (∀ y ∈ μ₁.support, IsTrivialOffPlaces {v} y ∧ Uni y) ∧
  (∀ η ∈ U, Near {v} 0 1 η) ∧ (∀ η, Near {v} 0 M' η → IsUnipotentFromRow n η → ∃ b, ∃ η' ∈ U, IsUnipotentFromRow 1 b ∧ Near {v} 0 1 b ∧ η = b * η') ∧ ∀ Φ : G k (n + 1) → ℂ, Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ → Lev {v} M Φ → Lev {v} M' (act μ₁ Φ) ∧
   ∀ g x, IsTrivialOffPlaces {v} g → IsUnipotentFromRow n g → gv v x = 1 → (∀ b, ∀ η ∈ U, IsUnipotentFromRow 1 b → g = b * η → co c 0 (act μ₁ Φ) (g * x) = if ‖(gv v b).val 0 0‖ ≤ 1 then co c 0 Φ (b * x) else 0) ∧
    ((∀ b, ∀ η ∈ U, IsUnipotentFromRow 1 b → g ≠ b * η) → co c 0 (act μ₁ Φ) (g * x) = 0)

end GeneralLinearForms.RecurrencesAndSeparation
