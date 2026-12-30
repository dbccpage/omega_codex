import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Twists
noncomputable section
namespace ArtinSoluble.L
variable {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]

structure TorusBasis (p : ℕ) [Fact p.Prime] (g : σ → G) : Prop where
  free : IsFreeFamily p g
  dense : Dense (Subgroup.closure (Set.range g) : Set G)

namespace Chars

def mon [Fintype σ] (g : σ → G) (m : σ → ℕ) (χ : Chars G C) : C := ∏ i, ((χ (g i) : C) - 1) ^ m i

def BDense (X : Set (Chars G C)) : Prop :=
  ∀ f : Chars G C → C, Hol f → (∃ M, ∀ χ, ‖f χ‖ ≤ M) → (∀ χ ∈ X, f χ = 0) → ∀ χ, f χ = 0

def GermDense (X : Set (Chars G C)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ f : Chars G C → C, Approx (ball C .univ ε) f → (∀ χ ∈ X, χ ∈ ball C .univ ε → f χ = 0) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ ∈ ball C .univ δ, f χ = 0

def positive (c : ι → G →₀ C) (K : ℕ) : Set (Chars G C) := {χ | ∀ i, ∃ k : ℕ, K ≤ k ∧ logForm (c i) χ = k}

def tateAlg (U : Set (Chars G C)) : Subalgebra C (U → C) :=
  Algebra.adjoin C {f | ∃ F : Chars G C → C, Approx U F ∧ ∀ χ : U, f χ = F χ}

end Chars
end ArtinSoluble.L
