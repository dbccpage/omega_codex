import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Lefschetz
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Transport
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two

open Module ProP.Family
open ProP.Count (Mat algebraicOver IsVarietyOver IsInertial tensorCoord)
open ProP.Count.Periods (HasExponent)
open ProP.Index (Specialisations decompositionSet moduli)

def HasHomBound {ι : ℂ ≃+* ℂ_[2]} {S : Set ℂ} (Ψ : Specialisations ι S) (G : Set ℂ) {g l : ℕ}
    [Fact l.Prime] {I : Type} (Y : I → Mat g ℂ) (π : I → (ℂ ≃+* ℂ) → Mat (g + g) ℤ_[l])
    (f : I → Mat (g + g) ℂ) (d : ℕ) : Prop :=
  ∀ Θ : ℕ, ∃ C : ℕ, ∀ (δ t : ℕ) (source target : Fin δ → I) (φ : Fin t → Fin δ → Mat (g + g) ℤ),
    (∀ b a, IsHom (Y (source a)) (Y (target a)) (φ b a)) →
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
    ∀ (ρ : ℕ) (q : ((Fin δ → Fin (g + g) × Fin (g + g)) → ℤ_[l]) →ₗ[ℤ_[l]] Fin ρ → ℤ_[l]),
      (∀ᶠ j in Ψ.filter, HasExponent (Ψ.scale j ^ (Θ * (δ + 1)))
        ((fun σ => q (tensorCoord source target φ (π · σ))) ''
          {σ ∈ decompositionSet G (Ψ.map j) | ∀ c ∈ K, σ c = c})) →
      ρ ≤ C * (δ + 1) ^ d * finrank ℚ (Submodule.span ℚ (Set.range (tensorCoord source target φ f)))

variable (ι : ℂ ≃+* ℂ_[2])

def HasSmallDiscBound (l : ℕ) [Fact l.Prime] {g : ℕ} {I : Type} (Ω : I → Mat g ℂ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ (X : I → Mat g ℂ) (x : ∀ i, Transport ι ε (Ω i) (X i)) (T : Finset ℂ),
    (∀ c ∈ T, IsAlgebraic ℚ_[2] (ι c)) → (∀ i, IsVarietyOver T (X i)) → (∃ i, ¬IsVarietyOver ∅ (X i)) →
    ∃ (Ψ : Specialisations ι (⋃ i, moduli (X i))) (G₀ : Finset ℂ),
      ↑G₀ ⊆ algebraicOver (⋃ i, moduli (X i)) ∧ ∀ G ⊇ G₀,
      ∀ (Y : I → Mat g ℂ) (y : ∀ i, Transport ι ε (Ω i) (Y i)) (F : I → Mat (g + g) ℂ),
        (∀ i, IsDeRhamFrame (X i) (F i)) →
        HasHomBound Ψ G Y (fun i σ => ProP.Count.tate l (X i) σ * (x i).tate l * ((y i).tate l)⁻¹)
          (fun i => F i * (x i).deRham * (y i).deRham⁻¹) T.card

def SmallDiscBound : Prop :=
  ∀ (l g : ℕ) [Fact l.Prime] (I : Type) [Finite I] (Ω : I → Mat g ℂ), l ≠ 2 → 0 < g →
    (∀ i, IsPeriodMatrix (Ω i) ∧ GoodReduction (ι : ℂ →+* ℂ_[2]) (Ω i)) → HasSmallDiscBound ι l Ω

def TateModulesAreUnramified : Prop :=
  ∀ (l g : ℕ) [Fact l.Prime] (Ω : Mat g ℂ), l ≠ 2 → IsVarietyOver ∅ Ω →
    GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) → (∀ c, IsAlgebraic ℚ c → ‖ι c‖ ≤ 1 → ‖ι (σ c - c)‖ < 1) →
        IsTateMatrix (l := l) σ Ω Ω 1

end MainClauses.AnabelianReciprocity.ProP.Two
