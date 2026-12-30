import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.ConstantExtension

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B GeometricTowerFields

def PlaceRestrictsToPlace : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']
    (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) (x : B.HPlace (kk p K) L'),
    x.1.comap (IntermediateField.inclusion (GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h)).toRingHom ≠ ⊤ ∧
    x.1.comap (algebraMap K L') ≠ ⊤ ∧
    ∀ (ka : Type) [Field ka] [Finite ka] [Algebra ka K] (c : ka),
      algebraMap ka K c ∈ x.1.comap (algebraMap K L')

def LiftsTransitiveOnValuationRings : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (L' : IntermediateField K (HE.Cl K)) (hLL : LL p K ≤ L')
    (Γ : Type) [Group Γ] (lift : Γ → HE.GK K) (U : Subgroup (HE.GK K)),
    (∀ u ∈ U, ∀ a ∈ L', u a = a) → (∀ σ ∈ HE.barPart p ⊤, ∃ γ, (lift γ)⁻¹ * σ ∈ U) →
    ∀ x x' : ValuationSubring L',
      x.comap (IntermediateField.inclusion hLL).toRingHom =
        x'.comap (IntermediateField.inclusion hLL).toRingHom →
      ∃ γ : Γ, ∀ a b : L', lift γ (a : HE.Cl K) = b → (a ∈ x ↔ b ∈ x')

end FunctionFieldLFunctionRoots
end G
end PadicSections
