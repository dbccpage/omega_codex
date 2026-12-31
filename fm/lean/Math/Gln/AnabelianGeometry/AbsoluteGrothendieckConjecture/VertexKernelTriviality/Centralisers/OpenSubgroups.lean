import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.BasesAndQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.OpenSubgroupSignature
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CuspCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CuspWords
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Schreier.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.WordLifting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.Main

namespace AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
open AbsoluteGrothendieck.CurveGroupType

theorem openSubgroupIsSurfaceGroup_holds₂ : ProfiniteSurfaceLocalTheorem.OpenSubgroupIsSurfaceGroup := ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType (SurfaceGroupStructure.openSubgroupHasType_of_wordNormalForm QuadraticWordNormalForm₂.nf_main SurfaceGroupStructure.as_bas SurfaceGroupStructure.as_word SchreierSpanningTrees.schreierBasis_statement
  WordLifting.cuspWordLifting_statement SurfaceGroupStructure.as_cnt (SurfaceGroupStructure.as_con ProfiniteSurfaceGroupLocal.CuspValues.character_values_on_cusp_elements) (SurfaceGroupStructure.as_zero ProfiniteSurfaceGroupLocal.CuspValues.character_values_on_cusp_elements))

theorem two_le_index_mul_sub_one_add_one {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {U : Subgroup F}
    (hU : IsOpen (U : Set F)) {g : ℕ} (hg : 2 ≤ g) : 2 ≤ U.index * (g - 1) + 1 := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have k : 0 < U.index := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
  have : 0 < U.index * (g - 1) := Nat.mul_pos k (by omega)
  omega

end AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
