import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.FittingIdeal
noncomputable section
namespace ArtinSoluble.L.Rep.Free
open ArtinSoluble.R ArtinSoluble.R.Divides
variable {A C P G ι : Type} [CommRing A] [CommRing C] [Algebra A C] [Group G] {u : A}

def blk {N : Subgroup G} [Fintype (G ⧸ N)] (η : G →* C) (z : ι → G ⧸ N → A) (i : ι) : C := ∑ g, z i g • η g.out

def rows (W : Bundle u P G) (N : Subgroup G) [Fintype (G ⧸ N)] (Q : Finset P) (m : ℕ) (η : G →* C) : Submodule C (Q ⊕ Q → C) :=
  .span C (blk η '' {z | Annihilates W N Q m z})

end ArtinSoluble.L.Rep.Free
