import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZerosUnderRotations

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity

def EntireFunctionIdentities (q σ : ℝ) (Pg Qg PΓ QΓ : ℂ[X]) (aR bR aL bL : ℂ → ℂ) (ζ : ℂ) (j : ℂ → ℂ) : Prop := ∃ (I₁ I₂ U j' : ℂ → ℂ) (c₁ c₂ c₃ c₄ b₁ b₂ b₃ b₄ : ℂ),
  Differentiable ℂ I₁ ∧ Differentiable ℂ I₂ ∧ Differentiable ℂ U ∧ Differentiable ℂ j ∧ Differentiable ℂ j' ∧ I₁ ≠ 0 ∧ I₂ ≠ 0 ∧ U ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ c₄ ≠ 0 ∧
  (∀ s : ℂ, σ < s.re → I₁ s * Pg.eval (ζ * (q : ℂ) ^ (-s)) * aR s = c₁ * exp (b₁ * s) * U s * Qg.eval (ζ * (q : ℂ) ^ (-s)) * bR s ∧
    I₂ s * Pg.eval (ζ * (q : ℂ) ^ (-s)) * aR s = c₂ * exp (b₂ * s) * j' s * U s * Qg.eval (ζ * (q : ℂ) ^ (-s)) * bR s ∧
    (I₁ s ≠ 0 → U s ≠ 0 → Qg.eval (ζ * (q : ℂ) ^ (-s)) ≠ 0 → aR s ≠ 0)) ∧
  ∀ s : ℂ, s.re < -σ → I₁ s * QΓ.eval (ζ * (q : ℂ) ^ (-s)) * aL s = c₃ * exp (b₃ * s) * U s * PΓ.eval (ζ * (q : ℂ) ^ (-s)) * j s * bL s ∧
    I₂ s * QΓ.eval (ζ * (q : ℂ) ^ (-s)) * aL s = c₄ * exp (b₄ * s) * U s * PΓ.eval (ζ * (q : ℂ) ^ (-s)) * bL s ∧ (U s ≠ 0 → aL s ≠ 0)

def St_dom : Prop := ∀ f g h : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ g → Differentiable ℂ h → f ≠ 0 → (∀ s, f s * g s = f s * h s) → ∀ s, g s = h s
def EntireCrossElimination : Prop := ∀ (D : Set ℂ) (f₁ f₂ h₁ h₂ N a b : ℂ → ℂ), IsOpen D → D.Nonempty → Differentiable ℂ f₁ → Differentiable ℂ f₂ → Differentiable ℂ h₁ → Differentiable ℂ h₂ →
  Differentiable ℂ N → N ≠ 0 → (∀ s ∈ D, f₁ s * a s = h₁ s * b s ∧ f₂ s * a s = h₂ s * b s ∧ (N s ≠ 0 → a s ≠ 0)) → ∀ s, f₁ s * h₂ s = f₂ s * h₁ s
def St_two : Prop := ∀ (q σ : ℝ) (Pg Qg PΓ QΓ : ℂ[X]) (aR bR aL bL : ℂ → ℂ) (ζ ζ₀ : ℂ) (j j₀ : ℂ → ℂ), 1 < q → Qg ≠ 0 → ζ ≠ 0 → ζ₀ ≠ 0 → EntireFunctionIdentities q σ Pg Qg PΓ QΓ aR bR aL bL ζ j → EntireFunctionIdentities q σ Pg Qg PΓ QΓ aR bR aL bL ζ₀ j₀ →
  (∃ c b : ℂ, c ≠ 0 ∧ ∀ s : ℂ, (PΓ * Pg).eval (ζ * (q : ℂ) ^ (-s)) * j s * (QΓ * Qg).eval (ζ₀ * (q : ℂ) ^ (-s)) =
      c * exp (b * s) * (QΓ * Qg).eval (ζ * (q : ℂ) ^ (-s)) * ((PΓ * Pg).eval (ζ₀ * (q : ℂ) ^ (-s)) * j₀ s)) ∧
    ∃ (j : ℂ → ℂ) (c b : ℂ), Differentiable ℂ j ∧ c ≠ 0 ∧ ∀ s : ℂ, (PΓ * Pg).eval (ζ * (q : ℂ) ^ (-s)) * (QΓ * Qg).eval (ζ₀ * (q : ℂ) ^ (-s)) =
      c * exp (b * s) * j s * (QΓ * Qg).eval (ζ * (q : ℂ) ^ (-s)) * ((PΓ * Pg).eval (ζ₀ * (q : ℂ) ^ (-s)) * j₀ s)
def St_core : Prop := ∀ (q : ℝ) (Pg Qg PΓ QΓ : ℂ[X]) (aR bR aL bL : ℂ → ℂ) (Z : Set ℂ), 1 < q → Pg ≠ 0 → Qg ≠ 0 → PΓ ≠ 0 → QΓ ≠ 0 → Z.Infinite → (∀ ζ ∈ Z, ‖ζ‖ = 1) →
  (∀ ζ ∈ Z, ∃ σ j, EntireFunctionIdentities q σ Pg Qg PΓ QΓ aR bR aL bL ζ j) → ∀ z ≠ 0, (PΓ * Pg).rootMultiplicity z = (QΓ * Qg).rootMultiplicity z

end GeneralLinearForms.GammaMultiplicativity
