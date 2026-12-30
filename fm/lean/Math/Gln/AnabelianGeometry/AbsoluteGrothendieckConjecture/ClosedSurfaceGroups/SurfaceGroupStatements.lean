import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.VisiblePoints

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure ClassHypotheses : Prop where
  ex : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p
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

def AbelRelation : Prop := ∀ X : Ctx p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull → ∀ XX, z.Reps XX →
    ∀ (i : Fin M.h) (k : Fin (M.d + 1)), ∑ x ∈ XX, (z.m x : z.G.CC) * z.eta x i k = 0

def I_Of : Prop := ClassHypotheses p → NoUniversalUnramifiedNorm p → W80.I_Cut p
def AbelRelationOfClassHypotheses : Prop := ClassHypotheses p → AbelRelation p
def S0_Of : Prop := ClassHypotheses p → WeightZeroCycleConstantClass₂ p → NoUniversalUnramifiedNorm p
def Cof_Of : Prop := ClassHypotheses p → NoUniversalUnramifiedNorm p → CofinalityStatement p
def R1_Of : Prop := ClassHypotheses p → NoUniversalUnramifiedNorm p → LevelEtaRankOne p
def Pt_Of : Prop := ClassHypotheses p → SectionGivesBlock p

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem
