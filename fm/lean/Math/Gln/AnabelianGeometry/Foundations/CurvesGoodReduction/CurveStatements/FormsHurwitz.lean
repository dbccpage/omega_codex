import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps

namespace PadicSections
namespace V

open B

def RiemannRochCanonicalCharZero₂ : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∃ (K : HDiv k F) (ω : KaehlerDifferential k F),
    ω ≠ 0 ∧ (∀ E : HDiv k F, O.FormIn E ω ↔ -K ≤ E) ∧ HDiv.deg K = 2 * (g : ℤ) - 2 ∧
    ∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g

def HurwitzTameCharZero : Prop := ∀ (k F F' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'], IsFunField k F → IsFunField k F' → ∀ g g' : ℕ, IsGenus k F g →
    IsGenus k F' g' → ∀ e : HPlace k F' → ℕ,
    (∀ V' : HPlace k F', ∃ V : HPlace k F, LiesOverWithRamificationIndex V' V (e V')) →
    (∀ V' : HPlace k F', ((e V' : ℕ) : k) ≠ 0) →
    2 * (g' : ℤ) - 2 = (Module.finrank F F' : ℤ) * (2 * (g : ℤ) - 2) +
      ∑ᶠ V' : HPlace k F', ((e V' : ℤ) - 1)

def HurwitzUnramifiedCharZero : Prop := ∀ (k F F' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'], IsFunField k F → IsFunField k F' → ∀ g g' : ℕ, IsGenus k F g →
    IsGenus k F' g' → (∀ V' : HPlace k F', ∃ V : HPlace k F, LiesOverWithRamificationIndex V' V 1) →
    (g' : ℤ) - 1 = (Module.finrank F F' : ℤ) * ((g : ℤ) - 1)

def HolomorphicFormsDimCharZero : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g →
    FiniteDimensional k (O.BoundedPoleForms k F 0) ∧ Module.finrank k (O.BoundedPoleForms k F 0) = g

def NoRegularVectorFieldCharZero : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → 2 ≤ g →
    ∀ δ : Derivation k F F, IsRegularDerivation δ → δ = 0

def HolomorphicFormsDimFiniteClosure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g →
    FiniteDimensional k (O.BoundedPoleForms k F 0) ∧ Module.finrank k (O.BoundedPoleForms k F 0) = g

def ResidueTheoremSumCharZero : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
    ∀ ω : KaehlerDifferential k F, {V | r V ω ≠ 0}.Finite ∧ ∑ᶠ V : HPlace k F, r V ω = 0

def FormsDimNoVectorFieldOfRiemannRoch : Prop := CurveBasicProperties.{0} → RiemannRochCanonicalCharZero₂ → HolomorphicFormsDimCharZero ∧ NoRegularVectorFieldCharZero

def HurwitzUnramifiedOfTameCharZero : Prop := HurwitzTameCharZero → HurwitzUnramifiedCharZero

def FormsDimFiniteClosureOfRiemannRoch : Prop := CurveBasicProperties.{0} → RiemannRochCanonicalFiniteClosure → HolomorphicFormsDimFiniteClosure

end V
end PadicSections
