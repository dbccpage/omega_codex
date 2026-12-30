import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Defs
import Gln.GaussianModel.Ramanujan.Averaging.Coefficients
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs

namespace ArthurParameters

open RamanujanBound MeasureTheory
open scoped NNReal

variable {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) (Γ : Type) [Group Γ] [MulAction Γ Ω]

structure IsL2LimitOfStepFunctions (f : Ω → ℂ) : Prop where
  memLp : MemLp f 2 𝒞.μ
  approx : ∀ ε > 0, ∃ g, 𝒞.IsStep g ∧ eLpNorm (f - g) 2 𝒞.μ < ε

structure IsSymmetry (τ : Ω ≃ᵐ Ω) : Prop where
  preserves : MeasurePreserving τ 𝒞.μ 𝒞.μ
  colours (B : Set Ω) : τ ⁻¹' B ∈ 𝒞.sets ↔ B ∈ 𝒞.sets
  comm (γ : Γ) (ω : Ω) : τ (γ • ω) = γ • τ ω

class IsSymmetric : Prop where
  out (f : Ω → ℂ) : IsL2LimitOfStepFunctions 𝒞 f → (∀ τ, IsSymmetry 𝒞 Γ τ → f ∘ τ =ᵐ[𝒞.μ] f) → ∃ c, f =ᵐ[𝒞.μ] fun _ => c

variable {Γ} in
def WeaklyContained {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : Representation ℂ Γ H) : Prop :=
  ∀ (a : Γ →₀ ℂ) (c : ℝ≥0), (∀ f : Ω → ℂ, 𝒞.IsStep f → eLpNorm (fun ω => a.sum fun γ z => z * f (γ⁻¹ • ω)) 2 𝒞.μ ≤ c * eLpNorm f 2 𝒞.μ) →
    ∀ v, ‖a.sum fun γ z => z • ρ γ v‖ ≤ c * ‖v‖

class SquareAveraging : Prop where
  averages {k : Type} [Field k] [IsAlgClosed k] [Countable k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p] {X : Variety k}
    {Γ Ω H : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : X.Covering Γ) (𝒞 : Colours Ω)
    [𝒞.Invariant Γ] [C.IsLamination 𝒞] [IsSymmetric 𝒞 Γ] {ρ : Representation ℂ Γ H} : WeaklyContained 𝒞 ρ → C.Averages ρ {0}

end ArthurParameters
