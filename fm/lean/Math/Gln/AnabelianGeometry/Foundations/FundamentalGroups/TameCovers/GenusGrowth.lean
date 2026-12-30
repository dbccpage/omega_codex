import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.NonOrdinaryPoint
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.TameFiniteRamification

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots B HR OrderBoundAtPoint RamifiedWittVectors EulerProductAndPowerSums AffineCurveCorrespondences

def G1b : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X₀ : Cv K) a₀, X₀.IsAdmissibleCurve p a₀ → ∃ c : ℕ, ∀ (X : Cv K) a (ka : Type) [Field ka] [Algebra ka X.F]
    (Z : Finset (B.HPlace ka X.F)) (g : ℤ), X.IsAdmissibleCurve p a → X₀.F ≤ X.F → (∀ y ∈ X.F, IsSeparable X₀.F y) →
    (∀ w, Gd X.F X.S w ↔ Gd X₀.F X₀.S w) → GeometricProLKernelSet p l X₀ ⊆ (X.G : Set (HE.GK K)) → IsRationalPlaceSetting p l X a ka Z → B.IsGenus ka X.F g →
    g + Z.card ≤ c * (GeometricGaloisSubgroup₃ p X).relIndex (GeometricGaloisSubgroup₃ p X₀)

def G1s : Prop := ∀ (p : ℕ) (k F M : Type) [Field k] [Field F] [Field M] [Algebra k F] [Algebra k M] [Algebra F M]
    [IsScalarTower k F M], p.Prime → IsAlgClosed k → CharP k p → IsFunField k F → IsFunField k M →
    FiniteDimensional F M → IsGalois F M → ¬ p ∣ Module.finrank F M → ∀ P : ValuationSubring F,
    (∑ᶠ (P' : HPlace k M) (_ : P'.1.comap (algebraMap F M) = P),
      ((Nat.card {σ : M ≃ₐ[F] M // P'.1.comap σ.toRingHom = P'.1} : ℤ) - 1)) ≤ Module.finrank F M

def G1h : Prop := ∀ (p : ℕ) (k F F' M : Type) [Field k] [Field F] [Field F'] [Field M] [Algebra k F] [Algebra k F'] [Algebra k M]
    [Algebra F F'] [Algebra F' M] [Algebra F M] [IsScalarTower k F M] [IsScalarTower k F' M] [IsScalarTower F F' M],
    p.Prime → IsAlgClosed k → CharP k p → IsFunField k F → IsFunField k F' → IsFunField k M →
    FiniteDimensional F M → IsGalois F M → ¬ p ∣ Module.finrank F M → ∀ (B : Finset (HPlace k F)),
    (∀ P' : HPlace k M, (∀ P ∈ B, P'.1.comap (algebraMap F M) ≠ P.1) →
      Nat.card {σ : M ≃ₐ[F] M // P'.1.comap σ.toRingHom = P'.1} = 1) →
    ∀ g g' gM : ℤ, IsGenus k F g → IsGenus k F' g' → IsGenus k M gM → 2 * g' - 2 ≤ (Module.finrank F F' : ℤ) * (2 * g - 2 + B.card)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
