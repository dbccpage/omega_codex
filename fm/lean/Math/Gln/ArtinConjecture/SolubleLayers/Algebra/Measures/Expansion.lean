import Mathlib
namespace ArtinSoluble.Expansion
open Finset
variable {ι κ R R' B B' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [CommRing R'] [CommRing B] [CommRing B']

def mono (X Y : ι → R) (J : Finset ι) : R := (∏ i ∈ J, X i) * ∏ i ∈ Jᶜ, Y i

def form (D : Finset ι → R) (X Y : ι → R) : R := ∑ J, D J * mono X Y J

def HasExpansion (f : R →+* B) (θ : R) (X Y : ι → R) (D : Finset ι → B) : Prop :=
  ∃ (s : R) (c : Finset ι → R), IsUnit (f s) ∧ s * θ = form c X Y ∧ ∀ J, f (c J) = f s * D J

end ArtinSoluble.Expansion
