import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.Tame

noncomputable section

namespace PadicSections
namespace G
namespace TameRiemannHurwitzGalois

open B

def TameRiemannHurwitzFiniteRamified : Prop :=
  ∀ (p : ℕ) (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'], p.Prime → IsAlgClosed k → CharP k p → IsFunField k F → IsFunField k F' →
    FiniteDimensional F F' → IsGalois F F' → ¬ p ∣ Module.finrank F F' →
    (Function.support fun P' : HPlace k F' =>
        (Nat.card {σ : F' ≃ₐ[F] F' // P'.1.comap σ.toRingHom = P'.1} : ℤ) - 1).Finite ∧
    ∀ g g' : ℤ, IsGenus k F g → IsGenus k F' g' →
      2 * g' - 2 = (Module.finrank F F' : ℤ) * (2 * g - 2) +
        ∑ᶠ P' : HPlace k F', ((Nat.card {σ : F' ≃ₐ[F] F' // P'.1.comap σ.toRingHom = P'.1} : ℤ) - 1)

end TameRiemannHurwitzGalois
end G
end PadicSections
