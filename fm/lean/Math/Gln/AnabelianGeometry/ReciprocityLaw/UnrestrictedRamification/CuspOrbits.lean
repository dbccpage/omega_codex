import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open MulAction Subgroup

variable {Q S T : Type} [Group Q] [Finite Q] [MulAction Q S] [MulAction Q T] [Finite S] [Finite T]

omit [Finite Q] [Finite S] in
theorem fixedBy_subset_of_mem_zpowers {x y : Q} (h : y ∈ zpowers x) : fixedBy S x ⊆ fixedBy S y :=
  fun s hs => (zpowers_le (H := stabilizer Q s)).2 hs h

omit [Finite Q] [Finite S] in
theorem fixedBy_eq_of_zpowers_eq {x y : Q} (h : zpowers y = zpowers x) : fixedBy S y = fixedBy S x :=
  (fixedBy_subset_of_mem_zpowers (h.ge (mem_zpowers x))).antisymm
    (fixedBy_subset_of_mem_zpowers (h.le (mem_zpowers y)))

omit [Finite Q] in
variable (S) in
theorem sum_card_fixedBy (H : Subgroup Q) [Fintype H] :
    ∑ y : H, Nat.card (fixedBy S y.1) = Nat.card (orbitRel.Quotient H S) * Nat.card H := by
  let _ (y : H) := Fintype.ofFinite (fixedBy S y)
  let _ := Fintype.ofFinite (Quotient (orbitRel H S))
  have := sum_card_fixedBy_eq_card_orbits_mul_card_group H S
  simp only [Fintype.card_eq_nat_card] at this
  exact this

theorem card_fixedBy_eq
    (h : ∀ H : Subgroup Q, Nat.card (orbitRel.Quotient H S) = Nat.card (orbitRel.Quotient H T))
    (x : Q) : Nat.card (fixedBy S x) = Nat.card (fixedBy T x) := by
  induction hx : zpowers x using WellFoundedLT.induction generalizing x with | ind H ih =>
  subst hx
  let _ := Fintype.ofFinite (zpowers x)
  have hsum := (sum_card_fixedBy S (zpowers x)).trans (h _ ▸ (sum_card_fixedBy T (zpowers x)).symm)
  have key (y : zpowers x) : Nat.card (fixedBy S y.1) = Nat.card (fixedBy T y.1) ∨
      fixedBy S y.1 = fixedBy S x ∧ fixedBy T y.1 = fixedBy T x :=
    (zpowers_le.2 y.2).lt_or_eq.imp (fun hy => ih _ hy y rfl)
      fun hy => ⟨fixedBy_eq_of_zpowers_eq hy, fixedBy_eq_of_zpowers_eq hy⟩
  rcases le_total (Nat.card (fixedBy S x)) (Nat.card (fixedBy T x)) with hle | hle
  · refine (Finset.sum_eq_sum_iff_of_le fun y _ => ?_).1 hsum ⟨x, mem_zpowers x⟩ (by simp)
    exact (key y).elim le_of_eq fun hy => by rwa [hy.1, hy.2]
  · refine ((Finset.sum_eq_sum_iff_of_le fun y _ => ?_).1 hsum.symm ⟨x, mem_zpowers x⟩ (by simp)).symm
    exact (key y).elim ge_of_eq fun hy => by rwa [hy.1, hy.2]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
