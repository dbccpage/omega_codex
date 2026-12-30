import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

theorem t2Space_tower_galois_group (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (h : Algebra.IsAlgebraic L A) : T2Space (towerGaloisGroup₂ k L A l S) := by
  haveI : Algebra.IsIntegral L (twT k L A l S) := inferInstance
  exact krullTopology_t2

end G
end PadicSections

end
