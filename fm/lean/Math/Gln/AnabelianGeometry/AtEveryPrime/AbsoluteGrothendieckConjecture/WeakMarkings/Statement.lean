import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Statement

namespace AbsoluteGrothendieck.WeakMarkings
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsCyclotomicSurfaceExtension HasNode Circ Over res)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂ LeglessNodalConclusion Can)
open AbsoluteGrothendieck.CharacterOnH2FromWeights (W1E HypW)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WeakMarkingCharacterEqChiOnOpenAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (u : Γ →* ℤ_[p]ˣ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π →
    Function.Surjective π → ProP p π.ker → MarkSys p α β x → IsWeakMarking p π x u → ChI p u → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π →
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x → ChO p u

def NodeGivesChiOnH2AtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → W1E p π → HasNode π →
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
      ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)

end

end AbsoluteGrothendieck.WeakMarkings
