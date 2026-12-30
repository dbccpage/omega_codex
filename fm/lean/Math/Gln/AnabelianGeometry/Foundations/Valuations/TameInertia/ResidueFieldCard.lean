import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ConstantApproximation

noncomputable section

namespace PadicSections
namespace G

variable {F : Type} [Field F] [Finite F]

theorem card_residueField_eq_card_of_one_lt_valuation_X (A : ValuationSubring (RatFunc F)) (hX : 1 < A.valuation RatFunc.X) :
    Nat.card (IsLocalRing.ResidueField A) = Nat.card F := by
  have hmem : ∀ c : F, (RatFunc.C c : RatFunc F) ∈ A.toSubring := fun c =>
    (A.valuation_le_one_iff _).1 (valuation_ratFunc_C_le_one A c)
  let ι : F →+* A := (RatFunc.C : F →+* RatFunc F).codRestrict A.toSubring hmem
  let φ : F →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp ι
  refine (Nat.card_eq_of_bijective φ ⟨φ.injective, ?_⟩).symm
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := exists_valuation_sub_C_lt_one_of_one_lt_X A hX (x : RatFunc F) x.2
  refine ⟨c, ?_⟩
  show IsLocalRing.residue A (ι c) = IsLocalRing.residue A x
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
  rw [← Valuation.map_neg]
  convert hc using 2
  show -((RatFunc.C c : RatFunc F) - (x : RatFunc F)) = _
  ring

end G
end PadicSections
