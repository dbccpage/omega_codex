import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k}
theorem finite_setOf_dim_sub_one_lt_dim_sub_point (D : Dv k Y.F) : {P | dm k (LL D) - 1 < dm k (LL (D - single P 1))}.Finite := by
  have le : ∀ P, D - single P 1 ≤ D := fun P => sub_le_self _ (single_nonneg.2 zero_le_one)
  by_cases z : 0 < dm k (LL D)
  · obtain ⟨f, f0, m⟩ := (riemannRochDim_pos_iff D).1 z
    refine ((ord_finite f).union D.support.finite_toSet).subset fun P o => by_contra fun n => ?_
    simp only [Set.mem_union, Function.mem_support, Finset.mem_coe, mem_support_iff, not_or, not_not] at n
    have := finiteDimensional_riemannRochSpace₂ D
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (riemannRochSpace_mono₁₂ (le P)) fun e => by
      simpa [n] using ((mem_riemannRochSpace _ f).1 (e.ge ((mem_riemannRochSpace D f).2 (.inr m)))).resolve_left f0 P)
    rw [← riemannRochDim_eq_finrank, ← riemannRochDim_eq_finrank] at this
    rw [Set.mem_ofPred_eq] at o
    omega
  · refine Set.finite_empty.subset fun P o => ?_
    have := riemannRochDim_mono (le P)
    rw [Set.mem_ofPred_eq] at o
    omega
theorem exists_points_dim_sub_sum_le_dim_sub_card (K : Dv k Y.F) (S : Finset (Place k Y.F)) (m : ℕ) : ∃ T : Finset (Place k Y.F), T.card = m ∧ (∀ P ∈ T, P ∉ S) ∧ ∀ U ⊆ T, dm k (LL (K - ∑ P ∈ U, single P 1)) ≤ dm k (LL K) - U.card := by
  induction m with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ m h =>
    obtain ⟨T, rfl, a, b⟩ := h
    have := infinite_places (k := k) (F := Y.F)
    obtain ⟨P, n⟩ := (((S ∪ T).finite_toSet.union (T.powerset.finite_toSet.biUnion fun U _ => finite_setOf_dim_sub_one_lt_dim_sub_point (K - ∑ P ∈ U, single P 1))).infinite_compl).nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finset.mem_union, not_or, Set.mem_iUnion, not_exists, Finset.mem_powerset] at n
    refine ⟨insert P T, Finset.card_insert_of_notMem n.1.2, Finset.forall_mem_insert .. |>.2 ⟨n.1.1, a⟩, fun U s => ?_⟩
    by_cases o : P ∈ U
    · have s' := Finset.subset_insert_iff.1 s
      have := b _ s'
      have := n.2 _ s'
      rw [Set.mem_ofPred_eq] at this
      rw [← Finset.sum_erase_add _ _ o, ← sub_sub, ← Finset.card_erase_add_one o]
      omega
    · exact b U ((Finset.subset_insert_iff_of_notMem o).1 s)
theorem deg_sum_single_one_eq_card₂ (U : Finset (Place k Y.F)) : deg (∑ P ∈ U, single P 1 : Dv k Y.F) = U.card := by
  induction U using Finset.cons_induction with
  | empty => exact deg_zero
  | cons P U n h => rw [Finset.sum_cons, deg_add, h, deg_single, Finset.card_cons]; push_cast; ring
theorem nonspecialPointsExist_of (rk : RiemannRochWithForms) : NonspecialPointsExist := by
  intro p _ k _ _ _ Y d x e g t K a b c S
  replace rk := rk p k Y d x e g t K a b c
  obtain ⟨T, t1, t2, t3⟩ := exists_points_dim_sub_sum_le_dim_sub_card K S (g + 1)
  let ε : Option (Fin g) ≃ T := Fintype.equivOfCardEq (by simp [t1])
  refine ⟨fun i => ε i, Subtype.val_injective.comp ε.injective, fun j => ⟨t2 _ (ε j).2, ?_⟩⟩
  rw [ε.sum_comp fun P => (single P.1 1 : Dv k Y.F), Finset.sum_coe_sort T fun P => (single P 1 : Dv k Y.F), ← Finset.sum_erase_eq_sub (ε j).2]
  have := t3 _ (T.erase_subset (ε j).1)
  have := Finset.card_erase_add_one (ε j).2
  have u := rk 0
  have v := rk (∑ P ∈ T.erase (ε j), single P 1)
  rw [riemannRochDim_zero, sub_zero, deg_zero] at u
  rw [deg_sum_single_one_eq_card₂] at v
  omega
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
