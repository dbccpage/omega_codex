import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family

namespace ArtinSoluble.Z

open Polynomial Pointwise

variable {p : ℕ} [Fact p.Prime]

def primeOf (G : Subgroup GQ) (v : QPlace) : Set QPlace := {w | ∃ g ∈ G, g • v = w}

structure OneFormMeasureTheorem (B : Base p) : Prop where
  isKatz : ∀ star (π : Form) S T, π.G ≤ B.E → B.IsModulus star π.G S T → B.IsKatz star π S T (B.katzThetaMeasure star π S T)
  unique : ∀ star (π : Form) S T, π.G ≤ B.E → B.IsModulus star π.G S T → ∀ θ, B.IsKatz star π S T θ →
    ∀ f, IsFn π.G S f → θ f = B.katzThetaMeasure star π S T f
  rational : ∀ star (π : Form) S T, π.G ≤ B.E → B.IsModulus star π.G S T → ∀ F : Subfield ℂ_[p],
    IsClosed (F : Set ℂ_[p]) → WittSubring p ≤ F.toSubring → (∀ v ∉ S, π.Unr v ∧ ∀ i, (π.H B.ι v).coeff i ∈ F) →
    ∀ f, IsFn π.G S f → (∀ g ∈ π.G, f g ∈ WittSubring p) → B.katzThetaMeasure star π S T f ∈ F
  natDegree : ∀ (π : Form) v, (π.H B.ι v).natDegree ≤ π.N
  norm : ∀ star (π : Form) S T, π.G ≤ B.E → B.IsModulus star π.G S T → ∀ v ∉ S, ∀ φ, IsFrob π.G v φ →
    ∀ f, IsFn π.G S f → B.katzThetaMeasure star π (S ∪ primeOf π.G v) T f =
      ∑ i ∈ Finset.range (π.N + 1), (π.H B.ι v).coeff i * B.katzThetaMeasure star π S T fun g => f (φ ^ i * g)
  twist : ∀ star (π : Form) S T, π.G ≤ B.E → B.IsModulus star π.G S T → ∀ χ π', IsChar π.G S χ →
    π.IsTwist B.ι χ π' → ∀ f, IsFn π.G S f → B.katzThetaMeasure star π' S T f = B.katzThetaMeasure star π S T (χ * f)
  extension : ∀ star (G G₁ : Subgroup GQ) T, G ≤ B.E → G₁ ≤ G → ∃ u : ℂ_[p], u ^ 4 = 1 ∧
    ((∀ g ∈ G, ∀ h ∈ G₁, g * h * g⁻¹ ∈ G₁) → Odd (G₁.relIndex G) → u = 1) ∧
    ∀ (π π₁ : Form) S χ, π.G = G → π₁.G = G₁ → B.IsModulus star G S T → IsChar G S χ →
      (π.IsInd π₁ → B.katzThetaMeasure star π₁ S T χ = u ^ π₁.N * B.katzThetaMeasure star π S T χ) ∧
      (π.IsBC π₁ → ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]), Fintype.card I = G₁.relIndex G →
        (∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1) → (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) →
        B.katzThetaMeasure star π₁ S T χ = u ^ π.N * ∏ i, B.katzThetaMeasure star π S T (χ * α i))
  conj : ∀ star (π : Form) S T, π.G ≤ B.E → B.IsModulus star π.G S T → ∀ a π' star', π.IsConj a π' →
    (a ∈ B.E ↔ star' = star) → ∀ f, IsFn π'.G (a • S) f →
    B.katzThetaMeasure star' π' (a • S) (a • T) f = B.katzThetaMeasure star π S T fun g => f (a * g * a⁻¹)

end ArtinSoluble.Z
