import Gln.ForMathlib.Analysis.Complex.VerticalStrips
import Gln.ForMathlib.NumberTheory.HeckeCharacter.RootNumber

noncomputable section
namespace HeckeLFunction
open NumberField AnalyticNumberTheory HeckeCharacter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

structure IsCompletion (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (Λ₀ : ℂ → ℂ) (c : ℂ) : Prop where
  nice : EntireBoundedInStrips Λ₀
  summ : ∀ s : ℂ, 1 < s.re → LSeriesSummable (normCoeff ψ) s
  eq : ∀ s : ℂ, 1 < s.re →
    Λ₀ s + c * (1 / (s - 1) - 1 / s) = (level m : ℂ) ^ (s / 2) * T.gammaFactor s * LSeries (normCoeff ψ) s

def FunctionalEquationStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ),
    m ≠ ⊥ → T.IsNormalized → IsHeckeCharacter m T.eval ψ → IsConductor m T.eval ψ →
    ∃ (Λ₀ Λ₀' : ℂ → ℂ) (c W : ℂ), IsCompletion m T ψ Λ₀ c ∧ IsCompletion m T.neg (conjChar ψ) Λ₀' c ∧
      (∀ s, Λ₀ s = W * Λ₀' (1 - s)) ∧ ‖W‖ = 1 ∧ (c ≠ 0 ↔ IsTrivialChar ψ) ∧ (IsTrivialChar ψ → W = 1) ∧
      (∃ β 𝔠, IsGaussSumData m β 𝔠) ∧ ∀ β 𝔠, IsGaussSumData m β 𝔠 → W = heckeRootNumber m T ψ β 𝔠

end HeckeLFunction
