import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.ComponentMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.MonomialDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IndexBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.EulerBound

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [CharZero CC]
  [IsUltrametricDist CC] [CompleteSpace CC]

theorem R6_of (S : gaussFieldSetting p CC) (hI : kummerImageIndexBoundAt S) (hE : eulerExpansionTowerAt S) :
    hasComponentMap S :=
  ⟨Nat.log p S.F.natDegree, Nat.pow_log_le_self p (gaussField_poly_natDegree_ne_zero S),
    componentMapOfInputsAt_thm S hI (rootMonomialDecompositionAt_holds S) hE⟩

theorem componentMapExists_of (S : gaussFieldSetting p CC) (hI : kummerImageIndexBoundAt S) (hE : eulerExpansionTowerAt S) :
    componentMapExistsAt S :=
  R6_of S hI hE

theorem R6_at_thm [IsAlgClosed CC] (S : gaussFieldSetting p CC) :
    hasComponentMapAtLevel S (Nat.log p S.F.natDegree) :=
  componentMapOfInputsAt_thm S (kummerImageIndexBoundAt_thm S) (rootMonomialDecompositionAt_holds S) (EulerTower_at_thm S)

theorem R6_thm [IsAlgClosed CC] (S : gaussFieldSetting p CC) : hasComponentMap S :=
  R6_of S (kummerImageIndexBoundAt_thm S) (EulerTower_at_thm S)

theorem componentMapExistsAt_thm [IsAlgClosed CC] (S : gaussFieldSetting p CC) : componentMapExistsAt S :=
  R6_thm S

theorem componentMapExists_thm : componentMapExists.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact componentMapExistsAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
