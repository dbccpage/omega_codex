import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs

namespace ArtinSoluble.C.Gal

variable {p : ℕ} {R ι : Type} [CommRing R] [DecidableEq ι] {K : LimitField p}

structure Placed (K : LimitField p) (X : Set (Place p)) (w : ι → Place p) : Prop where
  mem : ∀ i, w i ∈ X
  eq : ∀ i j, w j ∈ (w i).prime K → w j = w i

structure IsPrim (A : Type) [CommRing A] [Algebra A R] (ρ : MatRep K.toSubgroup Unit R) (w : ι → Place p) (c : ι → 𝔾 p →₀ R)
    (a : R) : Prop where
  cycle : ∀ i, IsCycle ρ (w i).D (c i)
  dual : ∀ i, ∃ h ∈ ρ.localOneCocycles A (w i), ∀ j, w j = w i → evalChainOnCocycle (c j) h = if j = i then a else 0

end ArtinSoluble.C.Gal
