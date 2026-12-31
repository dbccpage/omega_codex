import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.InfinitePrimeDivisors

namespace PadicSections
namespace G

open HE

theorem pow_dvd_card_rootsField_sub_one (F : Type) [Field F] (l b : ℕ) (hfin : Finite (rootsField F l b))
    (z : F) (hz : IsPrimitiveRoot z (l ^ b)) (hl : 0 < l) :
    l ^ b ∣ Nat.card (rootsField F l b) - 1 := by
  have hmem : z ∈ rootsField F l b := Subfield.subset_closure hz.pow_eq_one
  let z' : rootsField F l b := ⟨z, hmem⟩
  have hz0 : z' ≠ 0 := by
    intro h
    have h' : z = 0 := congrArg Subtype.val h
    exact hz.ne_zero (pow_pos hl b).ne' h'
  haveI := Fintype.ofFinite (rootsField F l b)
  have h1 := FiniteField.pow_card_sub_one_eq_one z' hz0
  have h2 : z ^ (Fintype.card (rootsField F l b) - 1) = 1 := by
    have h3 := congrArg Subtype.val h1
    simpa [z'] using h3
  rw [Nat.card_eq_fintype_card]
  exact hz.dvd_of_pow_eq_one _ h2

theorem card_rootsField_eq_ringChar_pow (F : Type) [Field F] (l b : ℕ) (hfin : Finite (rootsField F l b)) :
    ∃ c, Nat.card (rootsField F l b) = ringChar F ^ c ∧ (ringChar F).Prime := by
  haveI := Fintype.ofFinite (rootsField F l b)
  haveI : CharP (rootsField F l b) (ringChar F) :=
    (rootsField F l b).subtype.charP Subtype.val_injective (ringChar F)
  obtain ⟨n, hp, hn⟩ := FiniteField.card (rootsField F l b) (ringChar F)
  exact ⟨n, by rw [Nat.card_eq_fintype_card, hn], hp⟩

end G
end PadicSections
