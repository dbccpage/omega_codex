import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Hyp {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ) : Prop :=
  GalHypS p H0 F ρ ∧ SurfSys p ⊤ g a b ∧ InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b ∧ SenWeightsSurfaceGroups.Unif p ρ s

def DemushkinQuotientIsSurfaceGroupFormNonzero {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) : Prop :=
  (∃ g : ℕ, IsProPSurfaceQuotient p V (TowerIntersection p ρ V) g) ∧ ∃ (g : ℕ) (a b : Fin g → V) (l l' : F → ℤ_[p]), SurfSys p V g a b ∧
    IsContinuousHomKilling p V (TowerIntersection p ρ V) l ∧ IsContinuousHomKilling p V (TowerIntersection p ρ V) l' ∧ om p a b l l' ≠ 0

def DemushkinAllQuotientsSurfaceGroups : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    NoNeg p ρ → (∃ k : ℤ, k < 0 ∧ s k ≠ 0) → ∀ V : Subgroup F, IsOpen (V : Set F) → DemushkinQuotientIsSurfaceGroupFormNonzero p ρ V

def FullTowerIsCurveTower : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    NoNeg p ρ → (∀ V : Subgroup F, IsOpen (V : Set F) → DemushkinQuotientIsSurfaceGroupFormNonzero p ρ V) → ∀ k : ℤ, k < 0 → s k = 0

def WeightDetermination : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    AugmentationJetsHodgeTate p ρ → OnlyWeightsZeroOne p ρ

def QuotientByCuspInertia : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → AugmentationJetsHodgeTate p ρ → OnlyWeightsZeroOne p ρ

def MarkedExtensionHasNodalDatum : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    AugmentationJetsHodgeTate p ρ → OnlyWeightsZeroOne p ρ

def CurveGroupOfHodgeTateJets : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    MarkedGaloisHypotheses p H0 F ρ α β x → AugmentationJetsHodgeTate p ρ → L0.Ext p ρ1 ρ x → MagnusFoxCusps.AtCusp p ρ (x c0) → 2 ≤ n → L0.NoStableNoncuspidalProcyclic p ρ1 x →
    L1.IsCurve1 p ρ1 x g

def WeightConditionOfSenWeights : Prop := WeightDetermination p → WeightsZeroAndOne p
def CappingOfWeightCondition : Prop := WeightDetermination p → QuotientByCuspInertia p
def AllMarkedOfWeightCondition : Prop := WeightDetermination p → MarkedExtensionHasNodalDatum p
def CurveGroupOfWeightCondition : Prop := WeightDetermination p → CurveGroupOfHodgeTateJets p

end
end AbsoluteGrothendieck.UniformWeights
