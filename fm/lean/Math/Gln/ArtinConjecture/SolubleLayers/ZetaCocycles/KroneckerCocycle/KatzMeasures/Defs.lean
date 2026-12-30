import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.DivisibleDifferential
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]

def cellSet (γ : k) (x : n → k) : Set (n → k) := {y | ∀ i, IsIntegral ℤ ((y i - x i) / γ)}

def cell (γ : k) (x u : n → k) (e e' : n × X.Φ → ℕ) : Frac (n × X.Φ) := fun l w =>
  Function.extend (emb X.Φ) ((cellSet γ x).indicator fun y => WeilPairingLegendre.etr (u ⬝ᵥ y)) 0 l * ∏ a, w a ^ e a * star (l a) ^ e' a

structure IsCell (Z : Set (n → Af k)) (γ : k) (x u : n → k) : Prop where
  ne : γ ≠ 0
  u_ne : ∀ i, u i ≠ 0
  supp : ∃ S ⊆ Z, IsCompact S ∧ IsOpen S ∧ X.co ⁻¹' S = cellSet γ x
  disc : ∀ y, (∀ i, (y i - x i) / γ ∈ WeilPairingLegendre.disc X) → X.co y ∈ Z
  conn : ∀ y, X.co y ∈ Z → ∀ i, u i * y i ∈ WeilPairingLegendre.disc X

end ArtinSoluble.Z.K.Katz
