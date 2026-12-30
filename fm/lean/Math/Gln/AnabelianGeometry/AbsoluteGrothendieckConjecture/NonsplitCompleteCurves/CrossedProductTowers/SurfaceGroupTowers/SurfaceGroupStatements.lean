import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.GaussPoint.VisiblePoints

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure SurfaceClassHypotheses : Prop where
  ex : ClosedSurfaceGroupGalois.L0.BasicObjectsExist p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPoint p
  cu : ClosedSurfaceGroupGalois.L0.CuspStatement p
  iso : ClosedSurfaceGroupGalois.L0.KernelClassesInvariant p
  stepEx : ClosedSurfaceGroupGalois.L0.StepsExist p
  step : ClosedSurfaceGroupGalois.L0.StepProperties p
  nc : ClosedSurfaceGroupGalois.L0.FamilyContainsLevel p
  tr : ClosedSurfaceGroupGalois.L0.TransportPreservesMultiplicity p
  pair : ClosedSurfaceGroupGalois.L0.TransportsAndPairsExist p
  hi : ClosedSurfaceGroupGalois.L0.OldEtaComponentsGrowthBound p
  uex : ClosedSurfaceGroupGalois.Up.L0.MarkedGroupDataExist p
  upper_classesOfPoint : ClosedSurfaceGroupGalois.Up.L0.ClassesOfPoint p

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem
