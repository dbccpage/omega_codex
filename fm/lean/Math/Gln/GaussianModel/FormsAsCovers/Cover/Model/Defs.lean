import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.DiagonalEquation

namespace FormsAsCovers.Graph.Covered
open Grand Grand.Limit

class CoverPlaces (n : outParam ℕ) [HasField n] (P : Type) extends Meets (2 * frank n - 1) P where
  pair : P → Pair n
  chains (P) : IsChains fun p => (pair p).chain
  dets (P) : IsChains fun p => (pair p).det
  exists_flat {u : P → ℝ} : u ∈ units → ∃ φ U, FlatOn {p | IsFinite (pair p).det} U ∧ ∀ p, IsFinite (pair p).det → |u p - (pair p).val φ| ≤ U p
  size {H : P → ℝ} : IsConvex H → ∃ C, ∀ φ : Exponent (base n), deg (cl (fun p => |(pair p).det.val φ|) * cl H ^ (2 * frank n - 1)) ≤ C * φ.val.chebNorm

export CoverPlaces (pair)

abbrev CoverPlaces.of {n : ℕ} [HasField n] (P : Type) [h : PairPlaces n P] : CoverPlaces n P :=
  { h with exists_flat m := (PairPlaces.exists_exponent m).imp fun _ e => ⟨_, .zero, fun p _ => by simp [e p]⟩ }

end FormsAsCovers.Graph.Covered
