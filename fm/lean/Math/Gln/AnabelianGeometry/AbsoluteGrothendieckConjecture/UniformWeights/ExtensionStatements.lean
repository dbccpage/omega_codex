import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ExtensionWeightsOfInertiaSection : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    Continuous π → Function.Surjective π → ProP p π.ker → MarkSys p α β x → CrossedProductExtension.IsMarkedExtension p π x → ClosedSurfaceGroups.IsSectionConjOverInertia p π ρ →
    openSubgroupHomologyHodgeTate p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ) π.ker ρ →
    MarkedGaloisHypotheses p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ) π.ker ρ α β x ∧ (OnlyWeightsZeroOne p ρ → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π)
def LocalTheoremMarkedExtension (J : ActionCondition₂ p) : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) →
    Continuous π → Function.Surjective π → ProP p π.ker → MarkSys p α β x → CrossedProductExtension.IsMarkedExtension p π x → ClosedSurfaceGroups.IsSectionConjOverInertia p π ρ →
    openSubgroupHomologyHodgeTate p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ) π.ker ρ → J (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ) π.ker ρ → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    CrossedProductExtension.IsCurveE p π.ker.subtype π x g

end
end AbsoluteGrothendieck.UniformWeights
