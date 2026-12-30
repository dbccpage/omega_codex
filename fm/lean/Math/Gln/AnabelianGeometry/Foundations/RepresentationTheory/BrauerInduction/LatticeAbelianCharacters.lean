import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Products

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace BrauerInductionSpan

noncomputable def latticeAddCharOneDimRep {C : Type} [CommGroup C] (ψ : AddChar (Additive C) ℂ) :
    C →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
  (Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom).comp
    (ψ.toMonoidHom.toHomUnits)

theorem virtualCharacter_addChar {C : Type} [CommGroup C] (ψ : AddChar (Additive C) ℂ) :
    IsVirtualCharacter₂ (fun y : C => ψ (Additive.ofMul y)) := by
  refine ⟨1, 0, latticeAddCharOneDimRep ψ, 1, fun y => ?_⟩
  simp [latticeAddCharOneDimRep, Matrix.trace]
  rfl

open Classical in
theorem sum_addChar_neg_mul_eq_ite_card {C : Type} [CommGroup C] [Finite C] (a b : C) :
    ∑ ψ : AddChar (Additive C) ℂ, ψ (-(Additive.ofMul a)) * ψ (Additive.ofMul b) =
      if b = a then (Nat.card C : ℂ) else 0 := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have h1 : ∀ ψ : AddChar (Additive C) ℂ, ψ (-(Additive.ofMul a)) * ψ (Additive.ofMul b) =
      ψ (-(Additive.ofMul a) + Additive.ofMul b) := fun ψ => (AddChar.map_add_eq_mul _ _ _).symm
  simp only [h1]
  rw [AddChar.sum_apply_eq_ite]
  have h2 : (-(Additive.ofMul a) + Additive.ofMul b = 0) ↔ b = a := by
    rw [neg_add_eq_zero]; exact ⟨fun h => (Additive.ofMul.injective h).symm, fun h => by rw [h]⟩
  by_cases hb : b = a
  · rw [if_pos (h2.mpr hb), if_pos hb, ← Nat.card_eq_fintype_card]; rfl
  · rw [if_neg (fun h => hb (h2.mp h)), if_neg hb]

theorem isIntegral_addChar_apply {C : Type} [CommGroup C] [Finite C] (ψ : AddChar (Additive C) ℂ) (x : Additive C) :
    IsIntegral ℤ (ψ x) := by
  have : Fintype C := Fintype.ofFinite C
  have hpos : 0 < Fintype.card (Additive C) := Fintype.card_pos
  refine IsIntegral.of_pow hpos ?_
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  exact isIntegral_one

end BrauerInductionSpan
end GreenBrauerCharacters
end G
end PadicSections
