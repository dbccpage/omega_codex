import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem

noncomputable section

namespace PadicSections
namespace G

theorem quadraticFamilyWeight_mul (p : ℕ) [NeZero p] {F : Type} [Field F] [CharP F p]
    (ψ χ : F → AlgebraicClosure ℚ) (hψ : IsTraceAddChar p ψ) (hχ : IsFaithfulMulChar χ) (h k : ShiftScaleGroup p F) :
    QuadraticFamilyWeight p ψ χ (h * k) = QuadraticFamilyWeight p ψ χ h * QuadraticFamilyWeight p ψ χ k := by
  obtain ⟨_, hψa, _, _⟩ := hψ
  obtain ⟨_, _, hχm, _⟩ := hχ
  unfold QuadraticFamilyWeight
  have e1 : ((Multiplicative.toAdd (h * k).1).val : F) =
      ((Multiplicative.toAdd h.1).val : F) + ((Multiplicative.toAdd k.1).val : F) := by
    rw [Prod.fst_mul, toAdd_mul, ZMod.natCast_val, ZMod.natCast_val, ZMod.natCast_val,
      ZMod.cast_add (dvd_refl p)]
  have e2 : (((h * k).2⁻¹ : Fˣ) : F) = ((h.2⁻¹ : Fˣ) : F) * ((k.2⁻¹ : Fˣ) : F) := by
    rw [Prod.snd_mul, mul_inv, Units.val_mul]
  rw [e1, e2, hχm, show -(((Multiplicative.toAdd h.1).val : F) +
      ((Multiplicative.toAdd k.1).val : F)) / 2 = -((Multiplicative.toAdd h.1).val : F) / 2 +
      -((Multiplicative.toAdd k.1).val : F) / 2 by ring, hψa]
  ring

theorem card_shiftScaleGroup (p : ℕ) [NeZero p] {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (ShiftScaleGroup p F) = p * (Fintype.card F - 1) := by
  rw [Fintype.card_prod, Fintype.card_units]
  simp [ShiftScaleGroup, ZMod.card]

end G
end PadicSections
