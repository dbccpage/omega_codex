module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.AffineValuesIndependent

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open CategoryTheory AlgebraicGeometry Filter Topology

def HolomorphicHasStrictFDerivAt : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) (z : Fin n → ℂ), IsOpen V → z ∈ V →
    DifferentiableOn ℂ f V → HasStrictFDerivAt f (fderiv ℂ f z) z

def SectionDerivativesSeparate : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.IsExponential t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.levelMap u N M z)).left ⁻¹ᵁ W) →
      ∀ v : Fin A.dim → ℂ, v ≠ 0 → ∃ s : Γ(A.toOver.left, W),
        fderiv ℂ (fun z =>
          AbelianVariety.sectionValue (Additive.toMul (A.levelMap u N M z)).left W s) z₀ v ≠ 0

def SectionValuesJacobianOf : Prop :=
  HolomorphicHasStrictFDerivAt → SectionDerivativesSeparate → SectionValuesJacobian

end AbcNumberFields.ThetaHeights
