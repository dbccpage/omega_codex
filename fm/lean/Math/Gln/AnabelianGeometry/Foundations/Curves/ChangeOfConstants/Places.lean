import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.InvariantsReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k₀ k₁ F : Type} [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]

def placeMapOfConstantsEquiv (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (V : HPlace k₀ F) : HPlace k₁ F :=
  ⟨V.1, fun c => by rw [← e.apply_symm_apply c, he]; exact V.2.1 _, V.2.2⟩

def placeComapOfConstantsEquiv (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (V : HPlace k₁ F) : HPlace k₀ F :=
  ⟨V.1, fun c => by rw [← he]; exact V.2.1 _, V.2.2⟩

theorem constantsEquivPlaces_deg (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (V : HPlace k₀ F) : (placeMapOfConstantsEquiv e he V).deg = V.deg := by
  unfold HPlace.deg
  let j : (V.ring ⧸ (V.max).comap V.ring.subtype) ≃+
      ((placeMapOfConstantsEquiv e he V).ring ⧸ ((placeMapOfConstantsEquiv e he V).max).comap
        (placeMapOfConstantsEquiv e he V).ring.subtype) := AddEquiv.refl _
  have h := rank_eq_of_equiv_equiv (e : k₀ → k₁) j e.bijective (by
    intro r m
    induction m using Submodule.Quotient.induction_on with
    | H m =>
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      apply Subtype.ext
      show r • (m : F) = e r • (m : F)
      rw [Algebra.smul_def, Algebra.smul_def, he])
  exact (congrArg Cardinal.toNat h).symm
end

theorem constantsEquivPlaces_holds : ConstantsEquivPlaces := by
  intro k₀ k₁ F _ _ _ _ _ e he
  exact ⟨⟨placeMapOfConstantsEquiv e he, placeComapOfConstantsEquiv e he, fun V => rfl, fun V => rfl⟩,
    fun V => ⟨rfl, constantsEquivPlaces_deg e he V⟩⟩

end G
end PadicSections

end
