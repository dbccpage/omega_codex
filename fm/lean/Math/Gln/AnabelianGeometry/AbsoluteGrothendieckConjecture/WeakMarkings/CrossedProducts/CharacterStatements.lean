import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections

namespace AbsoluteGrothendieck.WeakMarkings.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (Ctx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsCyclotomicOnOpenSubgroup {X : Ctx p} (A : L0.Arith X) : Prop :=
  ∃ G3 : Subgroup (padicAbsGaloisGroup p), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ G3 → A.u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p)

def CyclotomicNearOneOfManyCusps (m : ℕ) : Prop := ∀ (X : Ctx p) (A : L0.Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → m ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → IsCyclotomicOnOpenSubgroup p A
def Sub_Cut : Prop := CyclotomicNearOneOfManyCusps p 2 → CyclotomicNearOneOfManyCusps p 1

end
end AbsoluteGrothendieck.WeakMarkings.U
