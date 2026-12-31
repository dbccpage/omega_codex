import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix Submodule
attribute [local instance 100] LieRing.ofAssociativeRing
theorem eq_and_eq_of_three_pow_add_eq {a b c d : ℕ} (h : 3 ^ a + 3 ^ d = 3 ^ c + 3 ^ b) (n : a ≠ b) : a = c ∧ b = d := by
  have k : ∀ x y : ℕ, x < y → 3 * 3 ^ x ≤ 3 ^ y := fun x y l => pow_succ' 3 x ▸ Nat.pow_le_pow_right (by simp) l
  have t : ∀ x y : ℕ, 0 < 3 ^ x ∧ (x = y ∧ 3 ^ x = 3 ^ y ∨ 3 * 3 ^ x ≤ 3 ^ y ∨ 3 * 3 ^ y ≤ 3 ^ x) := fun x y => ⟨by positivity, by
    rcases lt_trichotomy x y with l | rfl | l <;> simp [*]⟩
  have := t a b; have := t c a; have := t d c; have := t b d
  generalize 3 ^ a = A, 3 ^ b = B, 3 ^ c = C, 3 ^ d = D at *
  omega
theorem genusZero_PY_holds : ExistsTwoMatrixGenerators := fun C n _ _ _ _ => by
  let e := Fintype.equivFin n
  let d : n → C := fun i => 3 ^ (e i : ℕ)
  have D : (diagonal fun i => (3 : ℤ) ^ (e i : ℕ)).map (Int.castRingHom C) = diagonal d := by simp [d, diagonal_map]
  refine ⟨_, of fun _ _ => 1, (congrArg HasIndependentPowers D).mpr <| Fintype.linearIndependent_iff.2 fun g h => congrFun (eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := fun i => (3 : C) ^ (i : ℕ))
    (fun i j x => Fin.ext (Nat.pow_right_injective (a := 3) (by simp) (Nat.cast_injective (R := C) (by simpa using x)))) fun i => ?_), fun A t => ?_⟩
  · simpa [Matrix.sum_apply, diagonal_pow, d] using congrFun₂ h (e.symm i) (e.symm i)
  rw [D]
  generalize hL : LieSubalgebra.lieSpan C (Matrix n n C) _ = L
  have a : ∀ s : Finset (n × n), (of fun i j => ∏ q ∈ s, (d i - d j - (d q.1 - d q.2))) ∈ L := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact hL ▸ LieSubalgebra.subset_lieSpan (.inr (by ext; simp))
    | cons q s m h =>
      convert sub_mem (L.lie_mem (x := diagonal d) (hL ▸ LieSubalgebra.subset_lieSpan (.inl rfl)) h) (L.smul_mem (d q.1 - d q.2) h)
      ext i j
      simp only [Finset.prod_cons, Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  have b : ∀ i j, i ≠ j → single i j 1 ∈ L := fun i j x => by
    convert L.smul_mem (∏ q ∈ Finset.univ.erase (i, j), (d i - d j - (d q.1 - d q.2)))⁻¹ (a (Finset.univ.erase (i, j)))
    ext k l
    by_cases y : (k, l) = (i, j)
    · obtain ⟨rfl, rfl⟩ := y
      refine (single_apply_same ..).trans (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun q m z => Finset.ne_of_mem_erase m ?_)).symm
      have := eq_and_eq_of_three_pow_add_eq (a := e i) (d := e q.2) (c := e q.1) (Nat.cast_injective (R := C) (by push_cast; linear_combination z)) (Fin.val_ne_of_ne (e.injective.ne x))
      exact Prod.ext (e.injective (Fin.ext this.1.symm)) (e.injective (Fin.ext this.2.symm))
    · rw [single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact y rfl), Matrix.smul_apply, of_apply]
      exact (smul_eq_zero_of_right _ (Finset.prod_eq_zero (i := (k, l)) (by simpa using y) (sub_self _))).symm
  cases isEmpty_or_nonempty n with
  | inl => exact Subsingleton.elim 0 A ▸ L.zero_mem
  | inr o =>
    obtain ⟨o⟩ := o
    have : A = ∑ i, ∑ j, A i j • (single i j 1 - if i = j then single o o 1 else 0) := by
      simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_smul]
      rw [show ∑ i, A i i = 0 from t]
      simpa using matrix_eq_sum_single A
    rw [this]
    refine sum_mem fun i _ => sum_mem fun j _ => L.smul_mem _ ?_
    split_ifs with x
    · subst x
      by_cases y : i = o
      · simp [y]
      · simpa [Ring.lie_def] using L.lie_mem (b _ _ y) (b _ _ (Ne.symm y))
    · simpa using b _ _ x
end ProPGrothendieck.SurfaceGroupOuterActions.K
