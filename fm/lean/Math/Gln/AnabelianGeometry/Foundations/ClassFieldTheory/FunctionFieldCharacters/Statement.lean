import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.Character
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def TameClassFieldCharacter : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
  B.IsFunField ka K → ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K), x0 ∉ M → x0.deg = 1 →
  ∀ m : ℕ, 0 < m → m ∣ Nat.card ka - 1 →
  ∀ ch : B.HDiv ka K → HE.Cl K, (∀ D D', ch (D + D') = ch D * ch D') → (∀ D, ch D ^ m = 1) →
    (∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → ch D = 1) →
  ∃ et : HE.GK K →* (HE.Cl K)ˣ, IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∀ g, et g ^ m = 1) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) ∧
    ∀ V : B.HPlace ka K, V ∉ M → ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w = V.1 →
      ∀ g : HE.GK K, HE.FrobAt g w → ((et g : (HE.Cl K)ˣ) : HE.Cl K) = ch (Finsupp.single V 1)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
