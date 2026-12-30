import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement

namespace AbsoluteGrothendieck.SmoothCurveNoNode
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SmoothCurveGroupNoNode : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F),
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → 1 ≤ n → 3 ≤ 2 * g + n → IsCurve1 p ρ1 x g → NoStableNoncuspidalProcyclic p ρ1 x
def SmoothCurveExtensionNoNode : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    CrossedProductExtension.IsCurveE p π.ker.subtype π x g → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x
def CurveGroupIsMarkedExtension : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    CrossedProductExtension.IsCurveE p π.ker.subtype π x g → ProP p π.ker ∧
      (∃ (α β : Fin g → π.ker) (x' : Fin n → π.ker), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ MarkSys p α β x') ∧
      CrossedProductExtension.IsMarkedExtension p π x ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x
def CurveGroupEquivalence : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ)
    (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n), ProP p F → MarkSys p α β x → Ext p ρ1 ρ x →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ NoStableNoncuspidalProcyclic p ρ1 x) ↔ IsCurve1 p ρ1 x g)
def MarkedExtensionIsCurveGroupIff : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → CrossedProductExtension.IsMarkedExtension p π x →
    ((CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x) ↔ CrossedProductExtension.IsCurveE p π.ker.subtype π x g)
def ExistsCurveGroupInstance : Prop := p ≠ 2 → ∀ (g n : ℕ) (c0 : Fin n), 3 ≤ 2 * g + n →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F)
      (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
      (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x ∧
      OnlyWeightsZeroOne p ρ ∧ Ext p ρ1 ρ x ∧ HasHodgeTateHomology ρ1 ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) ∧ NoStableNoncuspidalProcyclic p ρ1 x ∧ IsCurve1 p ρ1 x g
def SurfaceGroupExample : Prop := p ≠ 2 → ∀ (g n : ℕ), 1 ≤ n → 3 ≤ 2 * g + n →
    ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
      (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker)
      (x : Fin n → π.ker), MarkedGraphOfGroups.Hyp p π α β x ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x

end
end AbsoluteGrothendieck.SmoothCurveNoNode
