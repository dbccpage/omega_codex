import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.AbelRelationStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenOperatorStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure ClassHypotheses₂AtEveryPrime : Prop where
  ex : ClosedSurfaceClasses.L0.ClosedGroupDataExist₂AtEveryPrime p
  cl : ClosedSurfaceClasses.L0.ClassesOfPointAtEveryPrime p
  cu : ClosedSurfaceClasses.L0.CuspStatementAtEveryPrime p
  iso : ClosedSurfaceClasses.L0.KernelClassesInvariantAtEveryPrime p
  stepEx : ClosedSurfaceClasses.L0.StepsExistAtEveryPrime p
  step : ClosedSurfaceClasses.L0.StepPropertiesAtEveryPrime p
  nc : ClosedSurfaceClasses.L0.FamilyContainsLevelAtEveryPrime p
  tr : ClosedSurfaceClasses.L0.TransportPreservesMultiplicityAtEveryPrime p
  pair : ClosedSurfaceClasses.L0.TransportsAndPairsExistAtEveryPrime p
  hi : ClosedSurfaceClasses.L0.OldEtaComponentsGrowthBoundAtEveryPrime p
  uex : ClosedSurfaceClasses.Up.L0.MarkedGroupDataExist₂AtEveryPrime p
  upper_classesOfPoint : ClosedSurfaceClasses.Up.L0.ClassesOfPointAtEveryPrime p
  gr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatementAtEveryPrime p
  uu : ClosedSurfaceClasses.Up.L0.TranslatesHaveSameClassesAtEveryPrime p
  dict : ClosedSurfaceClasses.L0.EigensectionDictionaryAtEveryPrime p
  kernelClassesInvariant₂ : ClosedSurfaceClasses.Up.L0.KernelClassesInvariantAtEveryPrime p
  b0 : SenOperatorHypothesesAtEveryPrime p

def AbelRelationAtEveryPrime : Prop := ∀ X : CtxAtEveryPrime p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → ∀ XX, z.Reps XX →
    ∀ (i : Fin M.h) (k : Fin (M.d + 1)), ∑ x ∈ XX, (z.m x : z.G.CC) * z.eta x i k = 0

def I_Of_atEveryPrime : Prop := ClassHypotheses₂AtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p → W80.I_Cut_atEveryPrime p

def AbelRelationOfClassHypotheses₂AtEveryPrime : Prop := ClassHypotheses₂AtEveryPrime p → AbelRelationAtEveryPrime p

def S0_Of_atEveryPrime : Prop := ClassHypotheses₂AtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p

def Cof_Of_atEveryPrime : Prop := ClassHypotheses₂AtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p → CofinalityStatementAtEveryPrime p

def R1_Of_atEveryPrime : Prop := ClassHypotheses₂AtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p → LevelEtaRankOneAtEveryPrime p

def Pt_Of_atEveryPrime : Prop := ClassHypotheses₂AtEveryPrime p → SectionGivesBlock₂AtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
