import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.MergingDegree
namespace ArtinSoluble.L.Purity₂.GluingLines
open Matrix Lin
set_option linter.unusedSectionVars false
variable {k σ ι m n : Type} [Field k] [CharZero k] [IsAlgClosed k] [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {r : m → σ} {c : n → σ} {f ζ ζ' : Matrix m n k → (ι → k) → k}

theorem Mergeable.exists_merged (h : Mergeable r c f) : ∃ ζ, Merged ζ ∧ ∀ w, Blk r c w → ζ w = f w :=
  MergingDegree.exists_merged (FractionRing (MvPolynomial ι k)) h

theorem Mergeable.unique (h : Mergeable r c f) (a : Merged ζ) (a' : Merged ζ') (e : ∀ w, Blk r c w → ζ w = f w)
    (e' : ∀ w, Blk r c w → ζ' w = f w) :
    ∃ d : σ → k, (∀ s, d s ≠ 0) ∧ ∀ W : Matrix m n k, ζ W = ζ' (diagonal (d ∘ r) * W * diagonal (d ∘ c)⁻¹) :=
  MergingDegree.unique (FractionRing (MvPolynomial ι k)) h a a' e e'

end ArtinSoluble.L.Purity₂.GluingLines
