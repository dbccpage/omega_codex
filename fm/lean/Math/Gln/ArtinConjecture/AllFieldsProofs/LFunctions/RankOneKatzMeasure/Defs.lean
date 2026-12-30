import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
set_option autoImplicit false

namespace ArtinAllFieldsProofs.C
open ArtinSoluble ArtinSoluble.Z Polynomial Pointwise

variable {p : ℕ} [Fact p.Prime]

structure RankOneKatzMeasure (B : Base p) : Prop where
  isKatz : ∀ star (π : Form) S T, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S T →
    B.IsKatz star π S T (B.katzThetaMeasure star π S T)
  unique : ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ θ, B.IsKatz star π S (B.P star) θ → ∀ f, IsFn π.G S f → θ f = B.katz star π S f
  rational : ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ F : Subfield ℂ_[p], IsClosed (F : Set ℂ_[p]) → WittSubring p ≤ F.toSubring →
    (∀ v ∉ S, π.Unr v ∧ ∀ i, (π.H B.ι v).coeff i ∈ F) →
    ∀ f, IsFn π.G S f → (∀ g ∈ π.G, f g ∈ WittSubring p) → B.katz star π S f ∈ F
  natDegree : ∀ (π : Form) v, π.N = 1 → (π.H B.ι v).natDegree ≤ π.N
  norm : ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ v ∉ S, ∀ φ, IsFrob π.G v φ → ∀ f, IsFn π.G S f →
    B.katz star π (S ∪ primeOf π.G v) f =
      ∑ i ∈ Finset.range (π.N + 1), (π.H B.ι v).coeff i * B.katz star π S fun g => f (φ ^ i * g)
  twist : ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ χ π', IsChar π.G S χ → π.IsTwist B.ι χ π' → ∀ f, IsFn π.G S f →
    B.katz star π' S f = B.katz star π S (χ * f)
  extension : ∀ star (G G₁ : Subgroup GQ), G ≤ B.E → G₁ ≤ G → ∃ u : ℂ_[p], u ^ 4 = 1 ∧
    ∀ (π π₁ : Form) S χ, π.N = 1 → π₁.N = 1 → π.G = G → π₁.G = G₁ → B.IsModulus star G S (B.P star) →
      IsChar G S χ → π.IsBC π₁ → ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]), Fintype.card I = G₁.relIndex G →
        (∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1) → (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) →
        B.katz star π₁ S χ = u ^ π.N * ∏ i, B.katz star π S (χ * α i)
  conj : ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ a π' star', π.IsConj a π' → (a ∈ B.E ↔ star' = star) → ∀ f, IsFn π'.G (a • S) f →
    B.katz star' π' (a • S) f = B.katz star π S fun g => f (a * g * a⁻¹)

end ArtinAllFieldsProofs.C
