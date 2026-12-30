import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CocycleExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Multiplicativity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CurvePoints


namespace AbsoluteGrothendieck.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem towerStabiliserGroup_of_orbitCount_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hCnt : OrbitCountBoundAtEveryPrime p) : TowerStabiliserGroupAtEveryPrime p := by
  intro X A hG Φ a T f τ hT hP
  exact ⟨tw_free_atEveryPrime Φ a T f τ hT hP, exists_isQ₅_atEveryPrime Φ T τ, fun q hq l => cocycle_mul_and_gHom_comp_atEveryPrime hI hYY hNL hCnt hG hT hP q hq l,
    fun l y' hs h0 hθ => exists_pnt_of_curve_point_atEveryPrime hI hYY hNL hG hT hP l y' hs h0 hθ⟩

end

end AbsoluteGrothendieck.W77.Tw
