import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.CanonicalFormsSeparatePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)

def CurveUnramifiedAlmostEverywhereAtEveryPrime : Prop := ∀ (q : ℕ) [Fact q.Prime] (K κ F : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Field F] [Algebra κ F] [IsAlgClosed F] (C : IntermediateField κ F), 2 ≤ q → Cv C ∅ →
  ∃ (t : Finset C) (c : Finset κ), ∀ (A : ValuationSubring κ) (a : RingAut F) (s : κ ≃ₐ[K] κ), (c : Set κ) ⊆ A → IsInertiaMap A s → (∀ x, a (algebraMap κ F x) = algebraMap κ F (s x)) → (∀ z ∈ t, a z = z) →
    ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms q (MaxProPUnramifiedKernel C ∅ q : Set (Ge C)), ∀ u v : Ge C, (∀ z, v.1 (a z) = a (u.1 z)) → l v = l u

end ProPGrothendieck.MotivicMarkedExtensions.T1.K
