import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Contragredient

noncomputable section

namespace PadicSections
namespace G

def PruferDualLatticeFreeFinite : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (J : Type) [AddCommGroup J],
    (∀ x : J, ∃ c : ℕ, (l ^ c) • x = 0) → (∀ x : J, ∃ y : J, l • y = x) →
    {x : J | l • x = 0}.Finite →
    Module.Free ℤ_[l] (J →+ PadicQuotientInt l) ∧ Module.Finite ℤ_[l] (J →+ PadicQuotientInt l)

def twistedDualAut (l : ℕ) [Fact l.Prime] (F : Type) [Field F] {J : Type} [AddCommGroup J]
    (ρ : HE.GK (RatFunc F) →* (AddMonoid.End J)ˣ) (g : HE.GK (RatFunc F)) :
    (J →+ PadicQuotientInt l) ≃ₗ[ℤ_[l]] (J →+ PadicQuotientInt l) :=
  LinearEquiv.smulOfUnit (ratFuncCyclotomicCharacter l F g) * pruferDualContragredient l J (ρ g)

theorem twistedDualAut_apply (l : ℕ) [Fact l.Prime] (F : Type) [Field F] {J : Type} [AddCommGroup J]
    (ρ : HE.GK (RatFunc F) →* (AddMonoid.End J)ˣ) (g : HE.GK (RatFunc F)) (φ : J →+ PadicQuotientInt l)
    (x : J) : twistedDualAut l F ρ g φ x =
      (ratFuncCyclotomicCharacter l F g : ℤ_[l]) • φ ((↑(ρ g)⁻¹ : AddMonoid.End J) x) := rfl

def cyclotomicTwistedPruferDualRep (l : ℕ) [Fact l.Prime] (F : Type) [Field F] {J : Type} [AddCommGroup J]
    (ρ : HE.GK (RatFunc F) →* (AddMonoid.End J)ˣ) :
    HE.GK (RatFunc F) →* ((J →+ PadicQuotientInt l) ≃ₗ[ℤ_[l]] (J →+ PadicQuotientInt l)) :=
  MonoidHom.mk' (twistedDualAut l F ρ) (by
    intro a b
    ext φ x
    show twistedDualAut l F ρ (a * b) φ x = twistedDualAut l F ρ a (twistedDualAut l F ρ b φ) x
    rw [twistedDualAut_apply, twistedDualAut_apply, twistedDualAut_apply, (ratFuncCyclotomicCharacter l F).map_mul a b,
      Units.val_mul, mul_smul, ρ.map_mul a b, mul_inv_rev]
    rfl)

theorem cyclotomicTwistedPruferDualRep_apply (l : ℕ) [Fact l.Prime] (F : Type) [Field F] {J : Type} [AddCommGroup J]
    (ρ : HE.GK (RatFunc F) →* (AddMonoid.End J)ˣ) (g : HE.GK (RatFunc F)) (φ : J →+ PadicQuotientInt l)
    (x : J) : cyclotomicTwistedPruferDualRep l F ρ g φ x =
      (ratFuncCyclotomicCharacter l F g : ℤ_[l]) • φ ((↑(ρ g)⁻¹ : AddMonoid.End J) x) := rfl

end G
end PadicSections
