import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.HeckeCharacter
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def characterOnDivisor {F' K' : Type} [Field F'] [Field K'] [Algebra F' K'] (nv : B.HPlace F' K' → F'ˣ)
    (ch : F'ˣ →* ℂˣ) (D : B.HDiv F' K') : ℂˣ :=
  D.prod fun V m => ch (nv V) ^ m

def RayCharacterReciprocity : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (Si : Finset (B.HPlace F' K')) (y : K') (nv : B.HPlace F' K' → F'ˣ) (ch : F'ˣ →* ℂˣ),
    B.IsFunField F' K' → y ≠ 0 →
    (∀ V : B.HPlace F' K', V ∉ Si → V.1.valuation y = 1) → IsResidueNormOfValue F' K' Si y nv →
    ∀ (a : K') (D : B.HDiv F' K'), a ≠ 0 → B.IsDivOf F' K' a D →
      (∀ V ∈ Si, V.1.valuation (a - 1) < 1) → characterOnDivisor nv ch D = 1

def RayCharacterSumVanishing : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K'] (g₀ : ℤ)
    (Si : Finset (B.HPlace F' K')) (χ : B.HDiv F' K' →+ Additive ℂˣ),
    B.IsFunField F' K' → B.IsGenus F' K' g₀ →
    (∀ (a : K') (D : B.HDiv F' K'), a ≠ 0 → B.IsDivOf F' K' a D →
      (∀ V ∈ Si, V.1.valuation (a - 1) < 1) → χ D = 0) →
    (¬ ∃ c : ℂ, ∀ V : B.HPlace F' K', V ∉ Si → 0 < V.deg →
      ((Additive.toMul (χ (Finsupp.single V 1)) : ℂˣ) : ℂ) = c ^ V.deg) →
    ∀ (n : ℕ) (E : Finset (B.HDiv F' K')), 2 * g₀ - 2 + ∑ V ∈ Si, (V.deg : ℤ) < n →
      IsEffectiveDivisorSetOfDegree Si n E → ∑ D ∈ E, ((Additive.toMul (χ D) : ℂˣ) : ℂ) = 0

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
