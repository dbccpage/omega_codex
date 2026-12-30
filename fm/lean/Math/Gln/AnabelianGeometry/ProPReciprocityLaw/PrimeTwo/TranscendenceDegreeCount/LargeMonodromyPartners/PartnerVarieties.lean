import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Filter Matrix ProP.Family ProP.Count ProP.Index

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

def HilbertApproximates : Prop :=
  ∀ (J : Type) [Finite J] (x y : J → ℂ) (G G' : Finset ℂ), Set.range x ⊆ G →
    ↑G ⊆ algebraicOver (Set.range x) → ↑G' ⊆ algebraicOver (Set.range x) →
    (∀ P : MvPolynomial J (algebraicClosure ℚ ℂ), P.aeval x = 0 → P.aeval y = 0) → ∀ ε > (0 : ℝ),
    ∃ ψ, IsSpecialisation G ψ ∧ (∀ c ∈ G, IsAlgebraic ℚ (ψ c)) ∧ (∀ j, ‖ι (ψ (x j) - y j)‖ ≤ ε) ∧
      ∀ σ : ℂ ≃+* ℂ, FixesAlgebraic σ → (∀ c ∈ G, σ c = c) →
        ∃ σ' ∈ decompositionSet G ψ, ∀ c ∈ G', σ' c = σ c

def ArePartners (l : ℕ) [Fact l.Prime] {g : ℕ} {I : Type} (X : I → Mat g ℂ) : Prop :=
  (∀ i, IsVarietyOver ∅ (X i)) ∧ ∀ u : I → Mat (g + g) (ZMod (l ^ 3)), (∀ i, HasMultiplier (u i) 1) →
    ∃ σ, ∀ i, IsConjugate σ (X i) (X i) ∧ (tate l (X i) σ).map (PadicInt.toZModPow 3) = u i

def NearbyPartnersExist : Prop :=
  ∀ (l g : ℕ) [Fact l.Prime] (I : Type) [Finite I] (Ω : I → Mat g ℂ), l ≠ 2 → 0 < g →
    (∀ i, IsPeriodMatrix (Ω i)) → ∀ ε > (0 : ℝ), ∃ X : I → Mat g ℂ, ArePartners l X ∧
      ∀ i, ∃ c : ℂ, ∀ β, ‖ι (c * null (X i) β - null (Ω i) β)‖ ≤ ε

def PartnersAreIndependent : Prop :=
  ∀ (l g : ℕ) [Fact l.Prime] (S : Set ℂ) (Ψ : Specialisations ι S) (G : Finset ℂ) (I J : Type) [Finite I]
    [Finite J] [Nonempty J] (X : I → Mat g ℂ) (Ω : J → Mat g ℂ), l ≠ 2 → 0 < g → ↑G ⊆ algebraicOver S →
    ArePartners l X → (∀ k, IsVarietyOver S (Ω k)) →
    ∃ (bad : Finset I) (Θ : ℕ), bad.card ≤ Nat.card J * (g + g) ^ 2 ∧
      ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → ∀ᶠ j in Ψ.filter,
      ∃ c : ℕ, l ^ c ≤ Ψ.scale j ^ Θ ∧ ∀ (v : I → Fin (g + g) → ℤ_[l]) (a : I → ℤ_[l]) (N : ℕ),
      ∃ σ ∈ decompositionSet G (Ψ.map j), (∀ z ∈ K, σ z = z) ∧
        (∀ k, (tate l (Ω k) σ).map (PadicInt.toZModPow N) = 1) ∧
        ∀ i ∉ bad, (tate l (X i) σ).map (PadicInt.toZModPow N) =
          (symplecticTransvection (v i) (l ^ c * a i)).map (PadicInt.toZModPow N)

end MainClauses.AnabelianReciprocity.ProP.Two.Count
