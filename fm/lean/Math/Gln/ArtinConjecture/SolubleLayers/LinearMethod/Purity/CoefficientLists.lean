import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Defs
namespace ArtinSoluble.L.Purity₂
open G Charts
variable {k ι ιω κ : Type} [Field k] [Fintype ι] [DecidableEq ι] [DecidableEq ιω] [Fintype κ] [DecidableEq κ]

structure Seen (r : ℕ) (π : κ → ι) (πω : κ → ιω) (a : Bool → Finset ι → k) (A : Bool → Finset κ → k) : Prop where
  nontrivial : Nontrivial ι
  a_ne : ∀ b, a b ∅ ≠ 0
  A_ne : ∀ b, A b ∅ ≠ 0
  simple : ∃ (t y : ι → k) (P : Polynomial k), ev (a true) t = 0 ∧ P.coeff 1 ≠ 0 ∧ ∀ u, ev (A true) ((t + u • y) ∘ π) = P.eval u
  top : ∀ w, A true {i | πω i = w} ≠ 0
  free : ∀ w (u : k), ∃ b, ev (A b) (fun i => if πω i = w then u else 0) ≠ 0
  coupled : ∀ i j, i ≠ j → a true ∅ * a true {i, j} ≠ a true {i} * a true {j}
  rank : ∀ g : Pair ι k, (∀ b J, a b J = a b ∅ * pminor (g b) J) → r ≤ (diff g).rank

def StablePair (r r' : ℕ) (π : κ → ι) (Δ : Set (Equiv.Perm κ)) (a : Bool → Finset ι → k) (A : Bool → Finset κ → k) : Prop :=
  ∃ (g : Pair ι k) (G : Pair κ k), (diff g).rank ≤ r ∧ (diff G).rank ≤ r' ∧ ∀ b, Pushes π (G b) (g b) ∧
    (∀ δ ∈ Δ, (G b).submatrix δ δ = G b) ∧ (∀ J, a b J = a b ∅ * pminor (g b) J) ∧ ∀ J, A b J = A b ∅ * pminor (G b) J

end ArtinSoluble.L.Purity₂
