import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.SurfaceGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.GaussPointStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure ClassHypothesesAtEveryPrime : Prop where
  ex : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExistAtEveryPrime p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPointAtEveryPrime p
  cu : ClosedSurfaceGroupGalois.L0.CuspStatementAtEveryPrime p
  iso : ClosedSurfaceGroupGalois.L0.KernelClassesInvariantAtEveryPrime p
  stepEx : ClosedSurfaceGroupGalois.L0.StepsExistAtEveryPrime p
  step : ClosedSurfaceGroupGalois.L0.StepPropertiesAtEveryPrime p
  nc : ClosedSurfaceGroupGalois.L0.FamilyContainsLevelAtEveryPrime p
  tr : ClosedSurfaceGroupGalois.L0.TransportPreservesMultiplicityAtEveryPrime p
  pair : ClosedSurfaceGroupGalois.L0.TransportsAndPairsExistAtEveryPrime p
  hi : ClosedSurfaceGroupGalois.L0.OldEtaComponentsGrowthBoundAtEveryPrime p
  uex : ClosedSurfaceGroupGalois.Up.L0.MarkedGroupDataExistAtEveryPrime p
  upper_classesOfPoint : ClosedSurfaceGroupGalois.Up.L0.ClassesOfPointAtEveryPrime p

def Pt_Of_atEveryPrime : Prop := ClassHypothesesAtEveryPrime p → SectionGivesBlockAtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem
