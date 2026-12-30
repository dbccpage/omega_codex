import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace V

open B

def PlacesHaveDegreeOne : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ V : HPlace k F, V.deg = 1

def PrincipalDivisorDegreeZero₄ : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ D ∈ Prin k F, HDiv.deg D = 0

def RiemannRochAlgClosed : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∃ K : HDiv k F, ∀ D : HDiv k F,
    (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g

def RiemannRochCanonical₂ : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∃ (K : HDiv k F) (ω : KaehlerDifferential k F),
    ω ≠ 0 ∧ (∀ E : HDiv k F, O.FormIn E ω ↔ -K ≤ E) ∧ HDiv.deg K = 2 * (g : ℤ) - 2 ∧
    ∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g

def HolomorphicFormsDimEqGenus : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g →
    FiniteDimensional k (O.BoundedPoleForms k F 0) ∧ Module.finrank k (O.BoundedPoleForms k F 0) = g

def HurwitzFormulaTame : Prop := ∀ (k F F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'], IsFunField k F → IsFunField k F' → ∀ g g' : ℕ, IsGenus k F g →
    IsGenus k F' g' → ∀ e : HPlace k F' → ℕ,
    (∀ V' : HPlace k F', ∃ V : HPlace k F, LiesOverWithRamificationIndex V' V (e V')) →
    (∀ V' : HPlace k F', ((e V' : ℕ) : k) ≠ 0) →
    2 * (g' : ℤ) - 2 = (Module.finrank F F' : ℤ) * (2 * (g : ℤ) - 2) +
      ∑ᶠ V' : HPlace k F', ((e V' : ℤ) - 1)

def HurwitzUnramified : Prop := ∀ (k F F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'], IsFunField k F → IsFunField k F' → ∀ g g' : ℕ, IsGenus k F g →
    IsGenus k F' g' → (∀ V' : HPlace k F', ∃ V : HPlace k F, LiesOverWithRamificationIndex V' V 1) →
    (g' : ℤ) - 1 = (Module.finrank F F' : ℤ) * ((g : ℤ) - 1)

def ResidueTheoremAlgClosed₂ : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → (∀ V : HPlace k F, ∃ r, IsResidueMapAt V r) ∧
    ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
      ∀ ω : KaehlerDifferential k F, {V | r V ω ≠ 0}.Finite ∧ ∑ᶠ V : HPlace k F, r V ω = 0

def NoRegularVectorField : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → 2 ≤ g →
    ∀ δ : Derivation k F F, IsRegularDerivation δ → δ = 0

def AutomorphismGroupFinite : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → 2 ≤ g → Finite (F ≃ₐ[k] F)

def PlaceStabilizerFinite : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → 1 ≤ g → ∀ V : HPlace k F,
    {σ : F ≃ₐ[k] F | ∀ a : F, a ∈ V.1 ↔ σ a ∈ V.1}.Finite

end V
end PadicSections
