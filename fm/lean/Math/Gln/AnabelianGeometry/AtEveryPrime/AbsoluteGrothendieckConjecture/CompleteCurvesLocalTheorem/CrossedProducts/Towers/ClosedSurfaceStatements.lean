import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.ClosedSurfaceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure ClassHypotheses₃AtEveryPrime : Prop where
  ex : ClosedSurfaceGroupGalois.L0.CrossedGroupDataExistAtEveryPrime p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPointAtEveryPrime p
  cu : ClosedSurfaceGroupGalois.L0.CuspStatementAtEveryPrime p
  iso : ClosedSurfaceGroupGalois.L0.KernelClassesInvariantAtEveryPrime p
  stepEx : ClosedSurfaceGroupGalois.L0.StepsExistAtEveryPrime p
  step : ClosedSurfaceGroupGalois.L0.StepPropertiesAtEveryPrime p
  nc : ClosedSurfaceGroupGalois.L0.FamilyContainsLevelAtEveryPrime p
  tr : ClosedSurfaceGroupGalois.L0.TransportPreservesMultiplicityAtEveryPrime p
  pair : ClosedSurfaceGroupGalois.L0.TransportsAndPairsExistAtEveryPrime p
  hi : ClosedSurfaceGroupGalois.L0.OldEtaComponentsGrowthBoundAtEveryPrime p
  uex : ClosedSurfaceGroupGalois.Up.L0.MarkedGroupDataExist₂AtEveryPrime p
  upper_classesOfPoint : ClosedSurfaceGroupGalois.Up.L0.ClassesOfPointAtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem
