import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.FiniteLayerStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.Generators

noncomputable section

namespace PadicSections
namespace G

open B

def KummerRadicalsOfExponentExtension : Prop :=
  ∀ (κ κ₁ : Type) [Field κ] [Field κ₁] [Algebra κ κ₁] (l : ℕ), l.Prime →
    (∃ ζ : κ, IsPrimitiveRoot ζ l) → FiniteDimensional κ κ₁ → IsGalois κ κ₁ →
    (∀ σ τ : κ₁ ≃ₐ[κ] κ₁, σ * τ = τ * σ) → (∀ σ : κ₁ ≃ₐ[κ] κ₁, σ ^ l = 1) →
    ∃ y : Fin (Module.finrank κ κ₁) → κˣ, (∀ i j, y i * (y j)⁻¹ ∈ twPow κ l → i = j) ∧
      ∀ i, ∃ z : κ₁, z ^ l = algebraMap κ κ₁ (y i)

def UnramifiedRadicalDivisorDivisible : Prop :=
  ∀ (κ₀ κ κ₁ : Type) [Field κ₀] [IsAlgClosed κ₀] [Field κ] [Field κ₁] [Algebra κ₀ κ]
    [Algebra κ κ₁] [Algebra κ₀ κ₁] [IsScalarTower κ₀ κ κ₁] (l : ℕ), l.Prime → (l : κ₀) ≠ 0 →
    IsFunField κ₀ κ → FiniteDimensional κ κ₁ → IsGalois κ κ₁ →
    (∀ (V : HPlace κ₀ κ₁) (σ : κ₁ ≃ₐ[κ] κ₁), (∀ a, σ a ∈ V.1 ↔ a ∈ V.1) → σ = 1) →
    ∀ (y : κˣ) (z : κ₁), z ^ l = algebraMap κ κ₁ y →
      ∃ D : HDiv κ₀ κ, IsDivOf κ₀ κ (y : κ) D ∧ ∀ V, (l : ℤ) ∣ D V

end G
end PadicSections
