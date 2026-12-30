import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def HeckeCharacterPullback : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 → Algebra.IsSeparable K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) →
  ∀ (M : Finset (B.HPlace ka K)) (M1 : Finset (B.HPlace ka1 K1)),
    (∀ w, w ∈ M1 ↔ ∃ v ∈ M, PlaceLiesOver₄ w v) →
  ∀ ch : Ide ka K →* (PadicAlgCl l)ˣ, IsHecke M ch →
    ∃ ch1 : Ide ka1 K1 →* (PadicAlgCl l)ˣ, IsHecke M1 ch1 ∧
      HasPullbackValues pi M1 ch (fun w => ch1 (piE pi1 (Finsupp.single w 1))) ∧
      (∀ n : ℕ, (∀ x, ch x ^ n = 1) → ∀ x, ch1 x ^ n = 1) ∧
      ∀ w ∈ M1, ∀ v : B.HPlace ka K, PlaceLiesOver₄ w v → ∀ a : K1, w.1.valuation a = 1 →
        (∀ w' : B.HPlace ka1 K1, PlaceLiesOver₄ w' v → w' ≠ w → w'.1.valuation (a - 1) < 1) →
        ∀ x : Ide ka1 K1, IsLocU w x → ((x : B.HPlace ka1 K1 → K1ˣ) w : K1) = a →
        ∀ y : Ide ka K, IsLocU v y → ((y : B.HPlace ka K → Kˣ) v : K) = Algebra.norm K a →
          ch1 x = ch y

end FunctionFieldLFunctionRoots
end G
end PadicSections
