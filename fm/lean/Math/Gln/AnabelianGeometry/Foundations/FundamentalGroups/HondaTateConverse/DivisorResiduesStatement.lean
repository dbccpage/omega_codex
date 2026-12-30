import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.KummerTheory

namespace PadicSections
namespace G

open Classical B ProSigmaTower

def DivisorResiduesPrimeChar : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], p.Prime → CharP k p →
    IsAlgClosed k → IsFunField k F →
    ∀ n : ℕ, 1 ≤ n → ∀ r : HPlace k F → ZMod n, (Function.support r).Finite →
      ∑ᶠ V, r V = 0 →
        ∃ f : F, f ≠ 0 ∧ ∀ V, ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V : ℤ) : ZMod n) = r V

end G
end PadicSections
