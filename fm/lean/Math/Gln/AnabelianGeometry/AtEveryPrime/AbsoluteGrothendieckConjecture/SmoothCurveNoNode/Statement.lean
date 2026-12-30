import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Statement

namespace AbsoluteGrothendieck.SmoothCurveNoNode
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SmoothCurveGroupNoNodeAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F),
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → 1 ≤ n → 3 ≤ 2 * g + n → IsCurve1 p ρ1 x g → NoStableNoncuspidalProcyclic p ρ1 x

def CurveGroupIsMarkedExtensionAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    CrossedProductExtension.IsCurveE p π.ker.subtype π x g → ProP p π.ker ∧
      (∃ (α β : Fin g → π.ker) (x' : Fin n → π.ker), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ MarkSys p α β x') ∧
      CrossedProductExtension.IsMarkedExtension p π x ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x

end

end AbsoluteGrothendieck.SmoothCurveNoNode
