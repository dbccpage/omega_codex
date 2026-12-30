import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement
namespace AbsoluteGrothendieck.InertiaProjectiveLifting
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InertiaProjectiveProP : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* H0),
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → Continuous π → Function.Surjective π → ProP p π.ker →
    ∃ s : H0 →* E, Continuous s ∧ ∀ σ, π (s σ) = σ
end
end AbsoluteGrothendieck.InertiaProjectiveLifting
