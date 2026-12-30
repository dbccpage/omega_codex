import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TheoremsFromClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplanePointClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.NoBranchPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.RamifiedTowerPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.GroupConditionEquivalence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RatioFieldUnion.Part02

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (closedSurfaceTowers_Gal closedSurfaceTowers_Om)
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPoint p
  pt : HyperplaneCocycleGivesClass p

def ExistsCompleteCurveInstance : Prop := p ≠ 2 → ∀ g : ℕ, 2 ≤ g →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F)
      (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
      (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ ∧
      SurfSys p ⊤ g a b ∧ CurveSurfaceGroup.Act p ρ1 ρ ∧ H2G p ρ1 a b ∧ OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ AbsoluteGrothendieck.L0.NoStableNoncuspidalProcyclic p ρ1 (nil F)

theorem hyperellipticOddAutFixesPlace_holds : HyperellipticOddAutFixesPlace := HyperellipticCase.hyperelliptic_odd_aut_fixes_place
theorem towerProperty_holds₂ : TowerProperty p := HyperellipticCase.towerProperty_of_riemannHurwitz (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Inj p) (closedSurfaceTowers_Dim p) (closedSurfaceTowers_RH p)
theorem curveGivesTower_holds₂ : CurveStatement p := CurveTowerFromActions.curveGivesTower_holds
theorem coreStatement_holds : CoreStatement₂ p := n_core (closedSurfaceTowers_Fix p) (closedSurfaceTowers_Lev p)
theorem classPointsOfHypotheses_holds : ClassPointsOfHypotheses p := n_pts
theorem algebraicFormsSpan_of_genusZero (h : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p) : Pt.AlgebraicFormsSpan p := K.algebraicFormsSpan_of_existence p h
theorem hyperplanePointGivesClass_of_cocycle₂ (h : HyperplaneCocycleGivesClass p) : HyperplanePointGivesBlock p := K.hyperplanePointGivesClass_of_cocycle h
theorem closedSurfaceTowers_inputs_of_towerProperty (h : In p) (hT : AbsoluteGrothendieck.ClosedSurfaceTowers.TowerProperty p) : AbsoluteGrothendieck.ClosedSurfaceTowers.In p :=
  ⟨h.ex, h.cl, algebraicFormsSpan_of_genusZero p h.ex, fun X A T => hyperplanePointGivesClass_of_cocycle₂ p h.pt X A (toFinitelyRamifiedPretower T), hT⟩
theorem complete_curve_noNode (h : In p) (hN : NodalStatement p) : SmoothCurveGroupNoNode p :=
  CurveTowerFromActions.smoothCurveGroupNoNode_of_points (curveGivesTower_holds₂ p) (towerProperty_holds₂ p) hN (coreStatement_holds p)
    (classPointsOfHypotheses_holds p h.ex h.cl (algebraicFormsSpan_of_genusZero p h.ex) (hyperplanePointGivesClass_of_cocycle₂ p h.pt))
theorem completeCurveCharacterisation_of_nodeGivesBranchPoint (h : In p) (hT : AbsoluteGrothendieck.ClosedSurfaceTowers.TowerProperty p) (hN : NodalStatement p) : CompleteCurveCharacterisation p :=
  CurveTowerFromActions.completeCurveCharacterisation_of_noNode (equivalenceWithoutWeights_of_inputs p (closedSurfaceTowers_inputs_of_towerProperty p h hT)) (complete_curve_noNode p h hN)
theorem existsCompleteCurveInstance_of_nodeGivesBranchPoint (h : In p) (hN : NodalStatement p) : ExistsCompleteCurveInstance p := by
  intro hp g hg
  obtain ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := existsCompleteCurveInstance_holds₂ p hp g hg
  exact ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, a, b, h1, h2, h3, h4, h5, h6,
    complete_curve_noNode p h hN hp G1 H0 F ρ1 ρ g hg h3 h7⟩

end AbsoluteGrothendieck.ClosedSurfaceTowers.N
