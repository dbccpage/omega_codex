import Gln.ForMathlib.Valuation.LocalAt
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.Place.Composite

namespace FunctionField

universe u

variable {k : Type*} {K : Type u} [Field k] [Field K] [Algebra k K]

open IsLocalRing in
theorem exists_placeOver_ring_eq {O : ValuationSubring K} (hk : ∀ c : k, algebraMap k K c ∈ O) :
    ∃ (S : Type u) (_ : Field S) (_ : Algebra k S) (φ : PlaceOver k K S), φ.ring = O := by
  let algebra : Algebra k (ResidueField O) :=
    ((residue O).comp ((algebraMap k K).codRestrict O hk)).toAlgebra
  exact ⟨_, _, algebra, { O.place with algebraMap_mem := hk, hom_algebraMap _ := rfl }, rfl⟩

end FunctionField
