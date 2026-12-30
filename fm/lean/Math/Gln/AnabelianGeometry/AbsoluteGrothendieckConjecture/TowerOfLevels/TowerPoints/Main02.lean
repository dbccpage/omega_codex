import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CurvePoints02

namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem towerStabiliserGroup_of_orbitCountBound₅ (hI : In p) (hYY : LimitPointProperties p) (hNL : LevelMatricesCocycle p) (hCnt : OrbitCountBound p) : TowerStabiliserGroup p := by
  intro X A hG Φ a T f τ hT hP
  exact ⟨tw_free Φ a T f τ hT hP, exists_isQ_of_embedding₂ Φ T τ, fun q hq l => isQ_mul_and_gHom_comp hI hYY hNL hCnt hG hT hP q hq l,
    fun l y' hs h0 hθ => exists_pnt_proportional_to_curvePoint hI hYY hNL hG hT hP l y' hs h0 hθ⟩

end
end AbsoluteGrothendieck.LevelTower.Tw
