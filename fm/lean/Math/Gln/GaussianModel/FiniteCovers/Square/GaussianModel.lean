import Gln.GaussianModel.FiniteCovers.Square.Defs
import Gln.GaussianModel.FiniteCovers.Entropy.Existence

namespace FiniteCoverTheory.Plane
open GaussianFoundations

theorem exists_gauss {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {S : Set Site} (c : S.Countable) :
    ∃ G : Entropy.Gauss P.c.C, Disjoint G.sites S :=
  have ⟨_, _, _, _, φ, _, h⟩ := P.origin
  Entropy.exists_gauss φ h c

end FiniteCoverTheory.Plane
