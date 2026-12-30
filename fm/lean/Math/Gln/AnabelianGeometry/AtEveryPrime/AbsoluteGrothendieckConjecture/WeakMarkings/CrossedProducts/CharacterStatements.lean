import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CharacterStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts

namespace AbsoluteGrothendieck.WeakMarkings.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsCyclotomicOnOpenSubgroupAtEveryPrime {X : CtxAtEveryPrime p} (A : L0.ArithAtEveryPrime X) : Prop :=
  ∃ G3 : Subgroup (padicAbsGaloisGroup p), IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ G3 → A.u σ = padicCyclotomicChar (σ : padicAbsGaloisGroup p)

def CyclotomicNearOneOfManyCuspsAtEveryPrime (m : ℕ) : Prop := ∀ (X : CtxAtEveryPrime p) (A : L0.ArithAtEveryPrime X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → m ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → IsCyclotomicOnOpenSubgroupAtEveryPrime p A

def Sub_Cut_atEveryPrime : Prop := CyclotomicNearOneOfManyCuspsAtEveryPrime p 2 → CyclotomicNearOneOfManyCuspsAtEveryPrime p 1

end

end AbsoluteGrothendieck.WeakMarkings.U
