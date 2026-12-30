import Mathlib

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module
theorem r_cl {I H : Type} [Fintype I] [AddCommGroup H] {a : I → H} {x : H} (h : x ∈ AddSubgroup.closure (Set.range a)) : ∃ m : I → ℤ, x = ∑ i, m i • a i := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup, Submodule.mem_span_range_iff_exists_fun] at h
  exact h.imp fun _ => Eq.symm
theorem r_rk {I H : Type} [Fintype I] [AddCommGroup H] [IsAddTorsionFree H] (a a' : I → H) (k : ∀ n : I → ℤ, ∑ i, n i • a' i = 0 → ∑ i, n i • a i = 0) (s : ∀ i, ∃ N : ℤ, N ≠ 0 ∧ N • a' i ∈ AddSubgroup.closure (Set.range a))
    (n : I → ℤ) (o : ∑ i, n i • a i = 0) : ∑ i, n i • a' i = 0 := by
  classical
  choose N n0 s using s
  let A := Fintype.linearCombination ℤ a
  let A' := Fintype.linearCombination ℤ a'
  have p0 : ∏ i, N i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => n0 i
  have r1 : finrank ℤ (LinearMap.range A') ≤ finrank ℤ (LinearMap.range A) := LinearMap.finrank_le_finrank_of_injective (f := ((∏ i, N i) • (LinearMap.range A').subtype).codRestrict _ (by
      rintro ⟨_, m, rfl⟩
      show (∏ i, N i) • ∑ i, m i • a' i ∈ _
      rw [Finset.smul_sum]
      refine sum_mem fun i _ => ?_
      obtain ⟨c, e⟩ := r_cl (s i)
      rw [smul_comm, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul, e]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨c, rfl⟩))) fun x y e => Subtype.ext (smul_right_injective H p0 (congrArg Subtype.val e))
  have le : LinearMap.ker A' ≤ LinearMap.ker A := k
  have r2 := (LinearMap.ker A).finrank_quotient_add_finrank
  have r3 := (LinearMap.ker A').finrank_quotient_add_finrank
  have r4 := ((LinearMap.ker A').submoduleOf (LinearMap.ker A)).finrank_quotient_add_finrank
  rw [A.quotKerEquivRange.finrank_eq] at r2
  rw [A'.quotKerEquivRange.finrank_eq] at r3
  rw [(Submodule.submoduleOfEquivOfLe le).finrank_eq] at r4
  obtain ⟨c, c0, e⟩ := finrank_eq_zero_iff.1 (show finrank ℤ (_ ⧸ (LinearMap.ker A').submoduleOf (LinearMap.ker A)) = 0 by omega) (Submodule.Quotient.mk ⟨n, o⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at e
  exact (smul_eq_zero_iff_right c0).1 ((A'.map_smul c n).symm.trans e)
theorem r_ac {K E : Type} [Field K] [CharZero K] [AddCommGroup E] (L : E →+ K) (q : Fin 2 → E → E) (m : Fin 2 → ℤ) (c : Fin 2 → K) (H : Set E) (h : ∀ i, m i ≠ 0 ∧ ∀ e ∈ H, q i e ∈ H ∧ q i (q i e) = m i • e ∧ L (q i e) = c i * L e)
    (a : ∀ e, q 0 (q 1 e) = -q 1 (q 0 e)) : ∀ e ∈ H, L e = 0 := fun e o => by
  have k : ∀ i j, L (q i (q j e)) = c i * c j * L e := fun i j => by rw [((h i).2 _ ((h j).2 e o).1).2.2, ((h j).2 e o).2.2, mul_assoc]
  have k0 := k 0 0
  have k1 := k 1 1
  have k2 := k 0 1
  rw [((h _).2 e o).2.1, map_zsmul, zsmul_eq_mul] at k0 k1
  rw [a, map_neg, k] at k2
  refine (mul_eq_zero.1 (show (2 * m 0 * m 1 : K) * L e = 0 by linear_combination 2 * m 1 * k0 + 2 * c 0 * c 0 * k1 - c 0 * c 1 * k2)).resolve_left ?_
  simp [(h 0).1, (h 1).1]
theorem r_B0 {R : Type} [Ring R] (q : Fin 2 → R) (m : Fin 2 → ℤ) (c' : q 1 * q 0 = -(q 0 * q 1)) (s : ∀ i, q i * q i = m i • 1) {x} (h : x ∈ AddSubgroup.closure {1, q 0, q 1, q 0 * q 1}) (i) : x * q i ∈ AddSubgroup.closure {1, q 0, q 1, q 0 * q 1} := by
  obtain ⟨A, hA⟩ : ∃ A, AddSubgroup.closure ({1, q 0, q 1, q 0 * q 1} : Set R) = A := ⟨_, rfl⟩
  rw [hA]
  obtain ⟨a0, a1, a2, a3⟩ : 1 ∈ A ∧ q 0 ∈ A ∧ q 1 ∈ A ∧ q 0 * q 1 ∈ A := by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact hA.le (AddSubgroup.subset_closure (by simp))
  refine (AddSubgroup.closure_le (A.comap (AddMonoidHom.mulRight (q i)))).2 ?_ h
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rintro _ (rfl | rfl | rfl | rfl) <;> show _ * _ ∈ A
  · rwa [one_mul]
  · rw [s]; exact zsmul_mem a0 _
  · rw [c']; exact neg_mem a3
  · rw [mul_assoc, c', mul_neg, ← mul_assoc, s, smul_one_mul]; exact neg_mem (zsmul_mem a2 _)
  · rwa [one_mul]
  · exact a3
  · rw [s]; exact zsmul_mem a0 _
  · rw [mul_assoc, s, mul_smul_one]; exact zsmul_mem a1 _
theorem r_q0 {A B : Type} [AddCommGroup A] [AddCommGroup B] (β : A →+ ℕ → B) (i : Function.Injective β) (q : Fin 2 → A → A) (q' : Fin 2 → AddMonoid.End B) (w : ∀ s z n, β (q s z) n = q' s (β z n)) :
    (q' 0 * q' 1 = -(q' 1 * q' 0) → ∀ e, q 0 (q 1 e) = -q 1 (q 0 e)) ∧ ∀ s (m : ℤ), q' s * q' s = m → ∀ e, q s (q s e) = m • e :=
  ⟨fun x e => i (funext fun n => by rw [map_neg, Pi.neg_apply, w, w, w, w]; exact DFunLike.congr_fun x (β e n)), fun s m x e => i (funext fun n => by simpa [w] using DFunLike.congr_fun x (β e n))⟩
end ProPGrothendieck.ProPGrothendieckLemmas
