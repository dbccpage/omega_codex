import Mathlib

namespace PadicSections.G.Mv

namespace TorsionCardQuotient

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q]

def mulN (P : Type) [AddCommGroup P] (n : ℕ) : P →+ P where
  toFun x := n • x
  map_zero' := smul_zero n
  map_add' x y := smul_add n x y

theorem card_tors_eq_card_quot [Finite P] (n : ℕ) :
    Nat.card {x : P // n • x = 0} = Nat.card (P ⧸ (mulN P n).range) := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mulN P n).ker
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mulN P n).range
  have h3 : Nat.card (P ⧸ (mulN P n).ker) = Nat.card (mulN P n).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (mulN P n)).toEquiv
  have h4 : Nat.card {x : P // n • x = 0} = Nat.card (mulN P n).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => Iff.rfl))
  have hpos : 0 < Nat.card (mulN P n).range := Nat.card_pos
  rw [h4]
  rw [h3] at h1
  have : Nat.card (mulN P n).range * Nat.card (mulN P n).ker =
      Nat.card (P ⧸ (mulN P n).range) * Nat.card (mulN P n).range := by rw [← h1, ← h2]
  rw [mul_comm (Nat.card (P ⧸ _))] at this
  exact Nat.eq_of_mul_eq_mul_left hpos this

theorem card_tors_le_of_surj [Finite P] (w : P →+ Q) (hw : Function.Surjective w) (n : ℕ) :
    Nat.card {x : Q // n • x = 0} ≤ Nat.card {x : P // n • x = 0} := by
  have hQ : Finite Q := Finite.of_surjective w hw
  rw [card_tors_eq_card_quot, card_tors_eq_card_quot]
  have hle : (mulN P n).range ≤ (mulN Q n).range.comap w := by
    rintro _ ⟨y, rfl⟩
    exact ⟨w y, by simp [mulN]⟩
  refine Nat.card_le_card_of_surjective (QuotientAddGroup.map _ _ w hle) ?_
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H q =>
    obtain ⟨p, rfl⟩ := hw q
    exact ⟨QuotientAddGroup.mk p, rfl⟩

end TorsionCardQuotient

end PadicSections.G.Mv
