import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.SquareToSurface
import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.Multiples
import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.Main

namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations
variable {W : Lin} [World W] [Sheaves W] [Places W] {D : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells D G}

theorem Surface.seesaw [Terms W K] (Q : Surface K) : Q.Seesaw := Q.hasSpans.seesaw

theorem Square.exists_surface (Q : Square K) : ∃ (_ : Terms W K) (Q : Surface K), Q.Scaling ∧ Q.Seesaw :=
  let ⟨_⟩ := K.nonempty_terms
  let ⟨Q⟩ := Q.nonempty_surface
  ⟨_, Q, Q.scaling, Q.seesaw⟩

end FiniteCoverTheory.DivisibilityMarkings.Av
