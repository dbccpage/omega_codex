import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.UnitCokernelBound
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnUnits.Eigenvalues
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.FinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RankFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProperCurveRank.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main

namespace PadicSections
namespace G

theorem twLiftAll : ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (B.HPlace k L)), twTowHyp k L A l S → CgLift l (towerGaloisGroup₂ k L A l S) := by
  intro k L A _ _ _ _ _ l S hT
  by_cases h0 : S.ncard = 0
  · exact (unramified_tower_lifting_and_rank_of_kummer (towerKummerTheory_of_layerTowerEqTower twLayer) k L A l S hT h0).1
  · exact towerGroup_character_lifting_of_nonempty (towerKummerTheory_of_layerTowerEqTower twLayer) l S hT (Nat.one_le_iff_ne_zero.2 h0)

theorem twEigC_close : TwEigC :=
  character_eigen_of_kummer_of_unit_coker (towerKummerTheory_of_layerTowerEqTower twLayer) (unit_coker_bound_of_function_field frobenius_units_eigenvalue_holds layer_finite_places_over) twLiftAll

end G
end PadicSections
