import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.DigitHomomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def NormDivisorDegreeFormula : Prop :=
  ∀ (k' K' K'' : Type) [Field k'] [Finite k'] [Field K'] [Algebra k' K'] [Field K''] [Algebra K' K'']
    [Algebra k' K''] [IsScalarTower k' K' K''], B.IsFunField k' K' → FiniteDimensional K' K'' →
    Algebra.IsSeparable K' K'' →
  ∀ (R : Type) [CommGroup R] (ν : B.HPlace k' K' → R) (a : K') (D' : B.HDiv k' K')
    (D'' : B.HDiv k' K''), a ≠ 0 → B.IsDivOf k' K' a D' →
    B.IsDivOf k' K'' (algebraMap K' K'' a) D'' →
  ∀ bel : B.HPlace k' K'' → B.HPlace k' K', (∀ x, (bel x).1 = x.1.comap (algebraMap K' K'')) →
  ∀ f : B.HPlace k' K'' → ℕ,
    (∀ x, Nat.card (IsLocalRing.ResidueField x.1) = Nat.card (IsLocalRing.ResidueField (bel x).1) ^ f x) →
    ∏ x ∈ D''.support, ν (bel x) ^ ((f x : ℤ) * D'' x) =
      (∏ w ∈ D'.support, ν w ^ (D' w)) ^ Module.finrank K' K''

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
