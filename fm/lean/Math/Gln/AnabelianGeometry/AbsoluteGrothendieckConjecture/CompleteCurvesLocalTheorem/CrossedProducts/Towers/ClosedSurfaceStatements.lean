import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.VisiblePoints

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure ClassHypotheses₃ : Prop where
  ex : ClosedSurfaceGroupGalois.L0.CrossedGroupDataExist p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPoint p
  cu : ClosedSurfaceGroupGalois.L0.CuspStatement p
  iso : ClosedSurfaceGroupGalois.L0.KernelClassesInvariant p
  stepEx : ClosedSurfaceGroupGalois.L0.StepsExist p
  step : ClosedSurfaceGroupGalois.L0.StepProperties p
  nc : ClosedSurfaceGroupGalois.L0.FamilyContainsLevel p
  tr : ClosedSurfaceGroupGalois.L0.TransportPreservesMultiplicity p
  pair : ClosedSurfaceGroupGalois.L0.TransportsAndPairsExist p
  hi : ClosedSurfaceGroupGalois.L0.OldEtaComponentsGrowthBound p
  uex : ClosedSurfaceGroupGalois.Up.L0.MarkedGroupDataExist₂ p
  upper_classesOfPoint : ClosedSurfaceGroupGalois.Up.L0.ClassesOfPoint p

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
