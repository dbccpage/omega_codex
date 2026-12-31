import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Defs
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity
open NumberField IsDedekindDomain AbsoluteGrothendieck.ConfigurationProductFibres
noncomputable section

def ConfigurationKummerClassTheorem : Prop := ∀ (k : Type) [Field k] [NumberField k] (e m : ℕ)
  (d : Fin (m + 2) → Fin (m + 2) → Hat k) (P : Set (HeightOneSpectrum (𝓞 k))),
  IsDegreeOrHalfDegree k e → Big e (m + 3) → IsImageOfUnit (d 0 1) 1 → (∀ i j, i < j → Val (d i j)) →
  NumberField.Set.HasDirichletDensity P 1 →
  (∀ v ∈ P, ∃ a : Fin (m + 2) → 𝓞 k, a 0 = 0 ∧ a 1 = 1 ∧
    ∀ i j, i < j → Res (d i j) v (a j - a i)) →
  ∃ x : Fin (m + 2) → k, x 0 = 0 ∧ x 1 = 1 ∧
    ∀ i j, i < j → ∃ y : kˣ, (y : k) = x j - x i ∧ IsImageOfUnit (d i j) y
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity
