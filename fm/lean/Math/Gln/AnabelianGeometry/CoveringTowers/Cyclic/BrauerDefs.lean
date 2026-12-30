import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open IsLocalRing Matrix

variable {S : Type} [CommRing S] (V : Type) [CommRing V] [IsLocalRing V] [Algebra S V]

structure IsCompletion (t : S) : Prop where
  ne_zero : algebraMap S V t ≠ 0
  maximalIdeal_eq : maximalIdeal V = Ideal.span {algebraMap S V t}
  complete : IsAdicComplete (maximalIdeal V) V
  saturated : ∀ s : S, algebraMap S V t ∣ algebraMap S V s →
    ∃ s' : S, algebraMap S V s = algebraMap S V t * algebraMap S V s'
  dense : ∀ v : V, ∃ a b : S, IsUnit (algebraMap S V b) ∧
    algebraMap S V t ∣ algebraMap S V b * v - algebraMap S V a

structure IsCover {ι : Type} (f : ι → S) : Prop where
  finite : Finite ι
  nonempty : Nonempty ι
  isUnit : ∀ α, IsUnit (algebraMap S V (f α))
  depth : HasDepthGE (1 : Submodule S (ResidueField V)) (Ideal.span (Set.range f)) 4

variable {V} {O : Type} [Ring O] [Algebra S O] {n : ℕ}

structure IsSplitting (tr : O →ₗ[S] S) (ρ : O →ₐ[S] Matrix (Fin n) (Fin n) V) : Prop where
  trace : ∀ z, (ρ z).trace = algebraMap S V (tr z)
  span : Submodule.span V (Set.range ρ) = ⊤

structure IsResidualFrame (ρ : O →ₐ[S] Matrix (Fin n) (Fin n) V) {ι : Type} (f : ι → S)
    (w l : ι → Fin n → V) : Prop where
  diagonal : ∀ α, residue V (l α ⬝ᵥ w α) = algebraMap S _ (f α)
  coefficient : ∀ α β z, ∃ s : S, residue V (l α ⬝ᵥ ρ z *ᵥ w β) = algebraMap S _ s

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
