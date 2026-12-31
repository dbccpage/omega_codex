import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.DivisorSumVanishing

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def IsRayEquivalent {F' K' : Type} [Field F'] [Field K'] [Algebra F' K'] (Si : Finset (B.HPlace F' K'))
    (D₁ D₂ : B.HDiv F' K') : Prop :=
  ∃ a : K', a ≠ 0 ∧ B.IsDivOf F' K' a (D₁ - D₂) ∧ ∀ V ∈ Si, V.1.valuation (a - 1) < 1

def ExistsCoprimeDegreePlaces : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')), B.IsFunField F' K' →
    ∃ V W : B.HPlace F' K', V ∉ Si ∧ W ∉ Si ∧ 0 < V.deg ∧ 0 < W.deg ∧ Nat.Coprime V.deg W.deg

def RiemannRochRayClassCount : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K'] (g₀ : ℤ)
    (Si : Finset (B.HPlace F' K')), B.IsFunField F' K' → B.IsGenus F' K' g₀ →
    ∀ (n : ℕ) (E : Finset (B.HDiv F' K')), 2 * g₀ - 2 + ∑ V ∈ Si, (V.deg : ℤ) < n →
      IsEffectiveDivisorSetOfDegree Si n E → ∃ N : ℕ, 0 < N ∧ ∀ D₀ : B.HDiv F' K', (∀ V ∈ D₀.support, V ∉ Si) →
        D₀.deg = (n : ℤ) → (E.filter fun D => IsRayEquivalent Si D D₀).card = N

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
