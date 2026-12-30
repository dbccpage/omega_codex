import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.OneElementStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.CardinalityFormula

namespace PadicSections
namespace G

theorem quadraticFixedCountPerElement_holds : QuadraticFixedCountPerElement := by
  intro p _ hp hp2 F _ _ _ hF t₀ m hm h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card F = N + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have hζN : (h.2 : F) ^ N = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (h.2 : F) h.2.ne_zero
    rwa [hN, Nat.add_sub_cancel] at this
  have hpN : N + 1 = p ^ 2 := by rw [← hN]; exact hF
  have hA : (((Multiplicative.toAdd h.1).val : ℕ) : AlgebraicClosure F) = 0 ↔
      Multiplicative.toAdd h.1 = 0 := by
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p]
    constructor
    · intro hd; rw [← ZMod.val_eq_zero]; exact Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
    · intro h0; rw [h0, ZMod.val_zero]; exact dvd_zero p
  have hζ : algebraMap F (AlgebraicClosure F) (h.2 : F) ≠ 0 := (map_ne_zero _).2 h.2.ne_zero
  have hζN' : algebraMap F (AlgebraicClosure F) (h.2 : F) ^ N = 1 := by
    rw [← map_pow, hζN, map_one]
  have hζi : algebraMap F (AlgebraicClosure F) ((h.2⁻¹ : Fˣ) : F) =
      (algebraMap F (AlgebraicClosure F) (h.2 : F))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  unfold QuadraticFixedPointCount FrobeniusPowFixedRoots FrobeniusOrbitNorm FrobeniusOrbitTrace
  simp only [hN, Nat.add_sub_cancel]
  convert card_fixed_points_quadraticFamily (K := AlgebraicClosure F) p N m hpN hm
    (algebraMap F _ (h.2 : F)) (algebraMap F _ ((h.2⁻¹ : Fˣ) : F)) (algebraMap F _ t₀)
    (((Multiplicative.toAdd h.1).val : ℕ) : AlgebraicClosure F) hζ hζN' hζi _ hA using 7 <;> simp only [hN]

end G
end PadicSections
