import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightFreeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers (H2G nil)
open AbsoluteGrothendieck.L0 (NoStableNoncuspidalProcyclic)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LocalTheoremCompleteCurvesFromWeights : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    GalHypS p H0 F ρ → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → H2G p ρ1 a b → OnlyWeightsZeroOne p ρ → NoStableNoncuspidalProcyclic p ρ1 (nil F) →
    IsCurve1 p ρ1 (nil F) g
def ClosedTheoremAsEquivalence : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    ProP p F → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ →
    ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ H2G p ρ1 a b ∧ NoStableNoncuspidalProcyclic p ρ1 (nil F)) ↔ IsCurve1 p ρ1 (nil F) g)
def LocalTheoremForExtension : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b →
    ((SurfaceGroupCrossedProduct.H2E p π a b ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker)) ↔
      CrossedProductExtension.IsCurveE p π.ker.subtype π (Fin.elim0 : Fin 0 → π.ker) g)
abbrev cW0 : ProfiniteSurfaceLocalTheorem.ExtensionCondition p := fun _ _ _ _ _ π => CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nil π.ker)
def LocalTheoremClosedSurfaceGroup : Prop := ProfiniteSurfaceLocalTheorem.ProfiniteLocalCriterion p (cW0 p)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
