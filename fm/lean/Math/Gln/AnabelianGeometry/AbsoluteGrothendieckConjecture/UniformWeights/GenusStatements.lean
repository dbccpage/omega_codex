import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def DemushkinSurfaceQuotientGenus : Prop := UniformWeightSurfaceGroups.SubAuxiliaryStatement p → UniformWeightSurfaceGroups.SymAuxiliaryStatement p → UniformWeightSurfaceGroups.TowerProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    NoNeg p ρ → (∀ V : Subgroup F, IsOpen (V : Set F) → DemushkinQuotientIsSurfaceGroupFormNonzero p ρ V) →
    (∀ V : Subgroup F, IsOpen (V : Set F) → IsProPSurfaceQuotient p V (TowerIntersection p ρ V) (1 + V.index * s 0)) ∧
    ∀ W V : Subgroup F, IsOpen (W : Set F) → IsOpen (V : Set F) → TowerIntersection p ρ W ≤ V →
      ∀ l : F → ℤ_[p], IsContinuousHomKilling p V (TowerIntersection p ρ W) l → IsContinuousHomKilling p V (TowerIntersection p ρ V) l

def FinalReductionOfTower : Prop := UniformWeightSurfaceGroups.SubAuxiliaryStatement p → UniformWeightSurfaceGroups.SymAuxiliaryStatement p → UniformWeightSurfaceGroups.TowerProperty p → FullTowerIsCurveTower p
def SenWeightsExistOfParts : Prop := UniformWeightSurfaceGroups.SubAuxiliaryStatement p → UniformWeightSurfaceGroups.SymAuxiliaryStatement p → UniformWeightSurfaceGroups.TowerProperty p → ThickLeavesTheorem p → DemushkinAllQuotientsSurfaceGroups p → WeightDetermination p

end
end AbsoluteGrothendieck.UniformWeights
