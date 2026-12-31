import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorOpenCell
open GeneralLinearForms.SpinorDefinitions

variable {R : Type} [CommRing R] {n : ℕ}

theorem row_mul (A B : SpinorMatrix R n) (r : Fin (2 ^ n)) : (A * B) r = A r ᵥ* B := by
  funext j; simp [Matrix.mul_apply, vecMul, dotProduct]

theorem fM_apply_eq_ite_insert (i : Fin n) (A B : Fin (2 ^ n)) : fM R i A B =
    if i ∉ (ix n).symm A ∧ (ix n).symm B = insert i ((ix n).symm A) then
      (-1) ^ (((ix n).symm A).filter (i < ·)).card else 0 := rfl

theorem lc_apply (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (a b : Fin (2 ^ n)) :
    lc γ x a b = ∑ i, x i * γ i a b := by
  simp [lc, Matrix.sum_apply]

theorem lc_row (γ : Fin n → SpinorMatrix R n) (x : Fin n → R) (a : Fin (2 ^ n)) :
    lc γ x a = ∑ i, x i • γ i a := by
  funext b; rw [lc_apply]; simp [Finset.sum_apply]

theorem lc_single (γ : Fin n → SpinorMatrix R n) (i : Fin n) : lc γ (Pi.single i 1) = γ i := by
  simp [lc, Pi.single_apply]

theorem lc_zero (γ : Fin n → SpinorMatrix R n) : lc γ 0 = 0 := by simp [lc]

theorem vf (q : Fin (2 ^ n) → R) (i : Fin n) (C : Finset (Fin n)) :
    (q ᵥ* fM R i) (ix n C) = if i ∈ C then
      (-1) ^ (((C.erase i).filter (i < ·)).card) * q (ix n (C.erase i)) else 0 := by
  simp only [vecMul, dotProduct, fM_apply_eq_ite_insert]
  rw [← (ix n).sum_comp]
  simp only [Equiv.symm_apply_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (C.erase i)]
    · rw [if_pos ⟨Finset.notMem_erase i C, (Finset.insert_erase h).symm⟩, mul_comm]
    · intro D _ hD
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hD (by rw [h2, Finset.erase_insert h1])
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun D _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨_, h2⟩
    exact h (by rw [h2]; exact Finset.mem_insert_self i D)

theorem ve (q : Fin (2 ^ n) → R) (i : Fin n) (C : Finset (Fin n)) :
    (q ᵥ* eM R i) (ix n C) = if i ∉ C then
      (-1) ^ ((C.filter (i < ·)).card) * q (ix n (insert i C)) else 0 := by
  simp only [vecMul, dotProduct, eM, transpose_apply, fM_apply_eq_ite_insert, Equiv.symm_apply_apply]
  by_cases h : i ∈ C
  · rw [if_neg (not_not_intro h)]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨h1, _⟩
    exact h1 h
  · rw [if_pos h, Finset.sum_eq_single (ix n (insert i C))]
    · rw [Equiv.symm_apply_apply, if_pos ⟨h, rfl⟩, mul_comm]
    · intro A _ hA
      rw [if_neg, mul_zero]
      rintro ⟨_, h2⟩
      exact hA (by rw [← h2, Equiv.apply_symm_apply])
    · intro h'; exact absurd (Finset.mem_univ _) h'

theorem fM_eq_zero_of_card_ne_succ {i : Fin n} {A B : Fin (2 ^ n)}
    (h : ((ix n).symm B).card ≠ ((ix n).symm A).card + 1) : fM R i A B = 0 := by
  rw [fM_apply_eq_ite_insert, if_neg]
  rintro ⟨h1, h2⟩
  exact h (by rw [h2, Finset.card_insert_of_notMem h1])

theorem apply_eq_mul_parity_of_card_ne_succ {A : SpinorMatrix R n} {x y : Fin n → R} {t : R}
    (hA : A = lc (eM R) x + lc (fM R) y + t • pM R n) (a b : Fin (2 ^ n))
    (h1 : ((ix n).symm a).card ≠ ((ix n).symm b).card + 1)
    (h2 : ((ix n).symm b).card ≠ ((ix n).symm a).card + 1) : A a b = t * pM R n a b := by
  subst hA
  simp only [Matrix.add_apply, Matrix.smul_apply, lc_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero (fun i _ => by rw [eM, transpose_apply, fM_eq_zero_of_card_ne_succ h1, mul_zero]),
    Finset.sum_eq_zero (fun i _ => by rw [fM_eq_zero_of_card_ne_succ h2, mul_zero])]
  ring

theorem pM_apply_eq_zero_of_ne {a b : Fin (2 ^ n)} (h : a ≠ b) : pM R n a b = 0 := by
  simp [pM, diagonal_apply_ne _ h]

end GeneralLinearForms.Proofs₂.SpinorOpenCell
