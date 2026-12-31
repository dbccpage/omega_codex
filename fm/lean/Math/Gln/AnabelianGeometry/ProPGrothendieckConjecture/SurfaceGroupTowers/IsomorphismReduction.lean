import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.IsomorphismGeneral
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem iso_of (hO : openSubgroupsFiniteConstants p) (hN : liftsDifferByInner p (Qb p) Q a b) (hR : towerRepresentationExists p (Qb p) Q) (hL : towerMapsRestrictExtend (Qb p) Q)
    (hU : fullTowerOfCompleteCurve p Q a b) (hF : FullTowerSolutionEqTop (Qb p) Q) : SurfaceTowerUniqueMorphism p Q a b :=
  iso_cut p Q a b (CurveGroupIsomorphisms.isomTheoremCompleteCurves_holds p) hO hN hR hL hU hF
end ProPGrothendieck
