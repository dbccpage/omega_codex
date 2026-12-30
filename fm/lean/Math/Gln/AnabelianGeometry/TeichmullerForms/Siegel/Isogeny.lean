import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable {R : Type*} [CommRing R] (ψ : ℚ_[p] → R) (θ : (n ⊕ n → ℚ_[p]) → R)

def withChar (a b : n → ℚ_[p]) : R := ψ (a ⬝ᵥ b / 2) * θ (Sum.elim b (-a))

def descend (y : n ⊕ n → ℚ_[p]) : R :=
  ψ (splitForm y / 2) * ∑ j : n → ZMod p,
    withChar ψ θ (fun i => ((j i).val - y (.inr i)) / p) fun i => p * y (.inl i)

def ascend (y : n ⊕ n → ℚ_[p]) : R :=
  ψ (splitForm y / 2) * ∑ j : n → ZMod p, ψ (∑ i, y (.inr i) * (j i).val) *
    withChar ψ θ (fun i => -(p * y (.inr i))) fun i => (y (.inl i) + (j i).val) / p

end MainClauses.AnabelianReciprocity.Forms.Siegel
