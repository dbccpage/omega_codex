import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenOperatorStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.VisiblePoints

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure ClassHypotheses₂ : Prop where
  ex : ClosedSurfaceClasses.L0.ClosedGroupDataExist₂ p
  cl : ClosedSurfaceClasses.L0.ClassesOfPoint p
  cu : ClosedSurfaceClasses.L0.CuspStatement p
  iso : ClosedSurfaceClasses.L0.KernelClassesInvariant p
  stepEx : ClosedSurfaceClasses.L0.StepsExist p
  step : ClosedSurfaceClasses.L0.StepProperties p
  nc : ClosedSurfaceClasses.L0.FamilyContainsLevel p
  tr : ClosedSurfaceClasses.L0.TransportPreservesMultiplicity p
  pair : ClosedSurfaceClasses.L0.TransportsAndPairsExist p
  hi : ClosedSurfaceClasses.L0.OldEtaComponentsGrowthBound p
  uex : ClosedSurfaceClasses.Up.L0.MarkedGroupDataExist₂ p
  upper_classesOfPoint : ClosedSurfaceClasses.Up.L0.ClassesOfPoint p
  gr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatement p
  uu : ClosedSurfaceClasses.Up.L0.TranslatesHaveSameClasses p
  dict : ClosedSurfaceClasses.L0.EigensectionDictionary p
  kernelClassesInvariant₂ : ClosedSurfaceClasses.Up.L0.KernelClassesInvariant p
  b0 : SenOperatorHypotheses p

def AbelRelation : Prop := ∀ X : Ctx p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull → ∀ XX, z.Reps XX →
    ∀ (i : Fin M.h) (k : Fin (M.d + 1)), ∑ x ∈ XX, (z.m x : z.G.CC) * z.eta x i k = 0

def I_Of : Prop := ClassHypotheses₂ p → NoUniversalUnramifiedNorm p → W80.I_Cut p
def AbelRelationOfClassHypotheses₂ : Prop := ClassHypotheses₂ p → AbelRelation p
def S0_Of : Prop := ClassHypotheses₂ p → NoUniversalUnramifiedNorm p
def Cof_Of : Prop := ClassHypotheses₂ p → NoUniversalUnramifiedNorm p → CofinalityStatement p
def R1_Of : Prop := ClassHypotheses₂ p → NoUniversalUnramifiedNorm p → LevelEtaRankOne p
def Pt_Of : Prop := ClassHypotheses₂ p → SectionGivesBlock₂ p

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
