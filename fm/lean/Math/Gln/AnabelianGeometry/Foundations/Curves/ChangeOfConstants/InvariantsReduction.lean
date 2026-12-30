import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Ordinarity

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def ConstantsEquivPlaces : Prop :=
  ∀ (k₀ k₁ F : Type) [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]
    (e : k₀ ≃+* k₁), (∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) →
    ∃ φ : HPlace k₀ F ≃ HPlace k₁ F, ∀ V, (φ V).1 = V.1 ∧ (φ V).deg = V.deg

def ConstantsEquivFunField : Prop :=
  ∀ (k₀ k₁ F : Type) [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]
    (e : k₀ ≃+* k₁), (∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) →
    IsFunField k₁ F → IsFunField k₀ F

def ConstantsEquivGenus : Prop :=
  ∀ (k₀ k₁ F : Type) [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]
    (e : k₀ ≃+* k₁), (∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) →
    ∀ g : ℤ, IsGenus k₁ F g → IsGenus k₀ F g

def ConstantsEquivPicTorsion : Prop :=
  ∀ (k₀ k₁ F : Type) [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]
    (e : k₀ ≃+* k₁), (∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) →
    ∀ n : ℕ, Nat.card (Pic0Tors k₀ F n) = Nat.card (Pic0Tors k₁ F n)

theorem algebraMap_symm_of_constantsEquiv {k₀ k₁ F : Type} [Field k₀] [Field k₁] [Field F] [Algebra k₀ F]
    [Algebra k₁ F] (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) :
    ∀ y, algebraMap k₀ F (e.symm y) = algebraMap k₁ F y := by
  intro y
  rw [← he, RingEquiv.apply_symm_apply]

theorem sameImageConstantsTransport_of (hF : ConstantsEquivFunField) (hG : ConstantsEquivGenus) (hP : ConstantsEquivPicTorsion) :
    SameImageConstantsTransport := by
  intro k₀ k₁ F _ _ _ _ _ e he h1
  exact ⟨hF k₀ k₁ F e he h1,
    fun g => ⟨hG k₁ k₀ F e.symm (algebraMap_symm_of_constantsEquiv e he) g, hG k₀ k₁ F e he g⟩,
    hP k₀ k₁ F e he⟩

end G
end PadicSections

end
