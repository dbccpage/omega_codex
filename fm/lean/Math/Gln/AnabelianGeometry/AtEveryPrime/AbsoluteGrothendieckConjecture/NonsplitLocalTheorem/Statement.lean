import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts

namespace AbsoluteGrothendieck.CrossedProductExtension
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb chi CtxAtEveryPrime Good)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NonsplitLocalTheoremAtLeastOneCuspAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    IsCurveE p π.ker.subtype π x g

def InertiaSectionAtCuspExistsAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (c0 : Fin n), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsMarkedExtension p π x → KernelHomologyHodgeTateZeroOne p π → ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x →
    ∃ ρ : ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ →* MulAut π.ker, ClosedSurfaceGroups.IsSectionConjOverInertia p π ρ ∧ MarkedGaloisHypothesesAtEveryPrime p (ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ) π.ker ρ α β x ∧ OnlyWeightsZeroOne p ρ ∧
      Good p ρ ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) ∧ NoStableNoncuspidalClass p ρ x

end

end AbsoluteGrothendieck.CrossedProductExtension
