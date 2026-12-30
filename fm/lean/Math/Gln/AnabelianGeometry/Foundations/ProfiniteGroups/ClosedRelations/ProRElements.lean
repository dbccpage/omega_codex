import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.Statement


namespace PadicSections
namespace G

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

def IsProRElement (r : ℕ) (y : G') : Prop :=
  ∀ M : Subgroup G', IsOpenNormalSubgroup M → ∃ k : ℕ, y ^ (r ^ k) ∈ M

def IsOpenKernelCharOn (r : ℕ) (N : Subgroup G) (be : G → ZMod r) : Prop :=
  (∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) ∧ IsOpen {x : G | x ∈ N ∧ be x = 0}

def HasVirtualCharForPrimes (D : ProfiniteCorrespondenceDatum G' G) (PR : Set ℕ) : Prop :=
  ∀ r ∈ PR, ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → Nat.card (G ⧸ N) < r →
    ∀ be : G → ZMod r, IsOpenKernelCharOn r N be → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
    ∃ (M H' : Subgroup G'), IsOpenNormalSubgroup M ∧ M ≤ H' ∧ IsOpenNormalSubgroup H' ∧ ¬ r ∣ H'.index ∧
      ∃ (d₁ d₂ : ℕ) (ρ₁ : H' →* GL (Fin d₁) ℂ) (ρ₂ : H' →* GL (Fin d₂) ℂ),
        (∀ y : H', (y : G') ∈ M → ρ₁ y = 1 ∧ ρ₂ y = 1) ∧
        ∀ (y : H') (x : G), IsProRElement r (y : G') → ((y : G'), x) ∈ D.CC →
          (ρ₁ y : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ y : Matrix (Fin d₂) (Fin d₂) ℂ).trace =
            ∑ᶠ ga : G ⧸ N, ζ ^ (be (ga.out * x * ga.out⁻¹)).val

def HasProRCharWitness (D : ProfiniteCorrespondenceDatum G' G) : Prop :=
  ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → ∃ r₀ : ℕ, ∀ r : ℕ, r.Prime → r₀ < r →
    ∃ (y₀ : G') (x₀ : G) (be₀ : G → ZMod r), IsProRElement r y₀ ∧ (y₀, x₀) ∈ D.CC ∧ IsOpenKernelCharOn r N be₀ ∧
      be₀ x₀ ≠ 0 ∧ ∀ ga : G, ga ∉ N → be₀ (ga * x₀ * ga⁻¹) = 0

def NormalizerHomOfInputs : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (D : ProfiniteCorrespondenceDatum G' G) (PR : Set ℕ), IsGoodCorrespondenceDatum D → PR.Infinite → (∀ r ∈ PR, r.Prime) →
      HasVirtualCharForPrimes D PR → HasProRCharWitness D → HasNormalizerHom D

end G
end PadicSections
