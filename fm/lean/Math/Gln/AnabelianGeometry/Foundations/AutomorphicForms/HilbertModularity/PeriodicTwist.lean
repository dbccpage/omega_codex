import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HilbertModularity.NarrowClassRepresentatives
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.IdealRecurrence
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.CommonIdempotent
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def PeriodicTwistModular : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ M L : ℕ, M ≠ 0 → L ≠ 0 → ∃ M' : ℕ, M' ≠ 0 ∧ ∀ (V : HilbertQuasimodularForms.T F → ℤ) (A φ : 𝓞 F → ℂ), HilbertQuasimodularForms.HasPolynomialTraceGrowth A →
    (∀ ν μ : 𝓞 F, (L : 𝓞 F) ∣ ν - μ → φ ν = φ μ) →
    HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) V (HilbertQuasimodularForms.ev A) → HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M') V (HilbertQuasimodularForms.ev (φ * A))

def RescalingModular : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (M : ℕ) (α β : 𝓞 F), M ≠ 0 → HilbertQuasimodularForms.Pos α → HilbertQuasimodularForms.Pos β → ∃ M' : ℕ, M' ≠ 0 ∧
    ∀ (V : HilbertQuasimodularForms.T F → ℤ) (A B : 𝓞 F → ℂ) (c : ℂ), (∀ ν μ : 𝓞 F, α * ν = β * μ → B ν = c * A μ) →
      (∀ ν, B ν ≠ 0 → β ∣ α * ν) → (∀ μ, A μ ≠ 0 → α ∣ β * μ) →
      HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M) V (HilbertQuasimodularForms.ev A) → HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ F M') V (HilbertQuasimodularForms.ev B)

def Ce : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 →
  ∃ 𝒜 : Finset (Ideal (𝓞 (Fx W))), IsNarrowClassRepresentatives W 𝒜 ∧
    ∀ 𝔱 ∈ 𝒜, IsCoprime 𝔱 (Ideal.span {(N : 𝓞 (Fx W))})

def ModularityOfModularSeries : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N M : ℕ)
  (𝒜 : Finset (Ideal (𝓞 (Fx W)))), TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → N ≠ 0 → M ≠ 0 →
  IsNarrowClassRepresentatives W 𝒜 → ∃ M' : Ideal (𝓞 (Fx W)) → ℕ, (∀ 𝔞, M' 𝔞 ≠ 0) ∧
    ∀ (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (x : Ideal (𝓞 (Fx W)) → Qb), IsMultiplicativeSystem W N x → HasModularSeriesAwayFromLevel W N M 𝒜 k x →
      ∀ 𝔞 : Ideal (𝓞 (Fx W)), 𝔞 ≠ ⊥ → ∀ n ∈ ({1, N} : Finset ℕ),
        HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) (M' 𝔞)) (fun τ => 2 + 2 * (k τ : ℤ)) (HilbertQuasimodularForms.ev (sr W x k 𝔞 n))

end RealQuadraticModularity
end G
end PadicSections
